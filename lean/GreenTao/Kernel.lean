module

public import GreenTao.Chain

@[expose] public section

/-!
# A proof checker for the Lean kernel

The certificates are lists of clauses. Each clause follows from earlier ones by unit propagation, and the last one is empty.
Here a clause is one natural number: bit `v` stands for the literal "variable `v` is true" and bit `V + v` for "variable `v`
is false". One propagation step is then a few operations on natural numbers, which the kernel does quickly.
All clauses of a certificate are stored in one binary tree. The definitions use recursors directly, because the kernel
evaluates them faster than compiled recursion.
-/

namespace Grt.Ker

open Std.Sat Grt.Win

/-! ## The checker -/

inductive Tree | leaf (n : ℕ) | node (a b : Tree)

/-- `b && x`; `x` is evaluated only if `b` is true. -/
noncomputable abbrev andK (b x : Bool) : Bool := @Bool.rec (fun _ => Bool) false x b

/-- Evaluates `x`; the result is `z` for `x = 0` and `k p` for `x = p + 1`. -/
noncomputable abbrev force (x : ℕ) (z : Bool) (k : ℕ → Bool) : Bool := @Nat.rec (fun _ => Bool) z (fun p _ => k p) x

/-- Clause number `i`. A leaf holds 128 clauses of `w` bits, `M` is the mask for one clause. -/
noncomputable def look (w M : ℕ) (D : Tree) (i : ℕ) : ℕ :=
  @Tree.rec (fun _ => ℕ → ℕ) (fun n _ => Nat.land (Nat.shiftRight n (Nat.mul w (Nat.land i 127))) M)
    (fun _ _ ia ib j => @Bool.rec (fun _ => ℕ) (ia (Nat.shiftRight j 1)) (ib (Nat.shiftRight j 1)) (Nat.beq (Nat.land j 1) 1))
    D (Nat.shiftRight i 7)

/-- Unit propagation. `F` is the set of false literals, `h` packs the numbers of the clauses to use, 20 bits each.
All of them must be smaller than `i`. The result is `true` if some clause has only false literals. -/
noncomputable def rup (V : ℕ) (L : ℕ → ℕ) (i fuel : ℕ) : ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ ih h F =>
      andK (Nat.ble (Nat.succ (Nat.land h 1048575)) i) <|
        force (L (Nat.land h 1048575)) false fun c =>
          force (Nat.xor (Nat.succ c) (Nat.land (Nat.succ c) F)) true fun r =>
            andK (Nat.beq (Nat.pow 2 (Nat.log2 (Nat.succ r))) (Nat.succ r)) <|
              ih (Nat.shiftRight h 20) (Nat.lor F (Nat.lor (Nat.shiftLeft (Nat.succ r) V) (Nat.shiftRight (Nat.succ r) V))))
    fuel

/-- Clauses `i, i + 1, …, n - 1` follow from the earlier ones. -/
noncomputable def go (V : ℕ) (L : ℕ → ℕ) (n : ℕ) (hs : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun i => Nat.beq i n)
    (fun h _ ih i => andK (rup V L i 1000000 h (L i)) (ih (Nat.succ i))) hs

/-- The number of a clause given as a list of literals. -/
def mask (V : ℕ) : List (ℕ × Bool) → ℕ
  | [] => 0
  | l :: c => Nat.lor (Nat.shiftLeft 1 (bif l.2 then l.1 else V + l.1)) (mask V c)

/-- Clauses `i, i + 1, …, n - 1` are the given ones. -/
noncomputable def init (V : ℕ) (L : ℕ → ℕ) (n : ℕ) (cs : List (List (ℕ × Bool))) : ℕ → Bool :=
  @List.rec (List (ℕ × Bool)) (fun _ => ℕ → Bool) (fun i => Nat.beq i n)
    (fun c _ ih i => andK (c.all fun l => Nat.ble (l.1 + 1) V) <| andK (Nat.beq (L i) (mask V c)) (ih (Nat.succ i))) cs

/-! ## Soundness -/

/-- Truth value of a literal. -/
def val (V : ℕ) (a : ℕ → Bool) (x : ℕ) : Bool := if x < V then a x else !a (x - V)

/-- The clause `c` is true. -/
def Holds (V : ℕ) (a : ℕ → Bool) (c : ℕ) : Prop := ∃ x < 2 * V, c.testBit x = true ∧ val V a x = true

/-- All clauses before `i` are true. Clause 0 is not used and must be 0. -/
def Upto (V : ℕ) (a : ℕ → Bool) (L : ℕ → ℕ) (i : ℕ) : Prop := ∀ j < i, j ≠ 0 ∨ L j ≠ 0 → Holds V a (L j)

theorem force_true {x : ℕ} {z : Bool} {k : ℕ → Bool} (h : force x z k = true) :
    (x = 0 ∧ z = true) ∨ ∃ p, x = p + 1 ∧ k p = true := by
  cases x with
  | zero => exact .inl ⟨rfl, h⟩
  | succ p => exact .inr ⟨p, rfl, h⟩

theorem andK_true {b x : Bool} (h : andK b x = true) : b = true ∧ x = true := by
  cases b with
  | false => exact absurd h (by simp [andK])
  | true => exact ⟨rfl, h⟩

theorem look_le (w M : ℕ) (D : Tree) (i : ℕ) : look w M D i ≤ M := by
  unfold look
  generalize Nat.shiftRight i 7 = j
  induction D generalizing j with
  | leaf n => exact Nat.and_le_right
  | node a b ha hb =>
    change (@Bool.rec (fun _ => ℕ) _ _ (Nat.beq (Nat.land j 1) 1)) ≤ M
    cases Nat.beq (Nat.land j 1) 1
    · exact ha _
    · exact hb _

section
variable {V : ℕ} {a : ℕ → Bool} {L : ℕ → ℕ} {i : ℕ}

theorem rup_sound (hL : ∀ j, L j < 2 ^ (2 * V)) (hp : Upto V a L i) (fuel : ℕ) :
    ∀ h F, (∀ x < 2 * V, F.testBit x = true → val V a x = false) → rup V L i fuel h F ≠ true := by
  induction fuel with
  | zero => intro h F _ hr; exact absurd hr (by simp [rup])
  | succ fuel ih =>
    intro h F hF hr
    obtain ⟨h1, hr⟩ := andK_true hr
    obtain ⟨-, h0⟩ | ⟨c, hc, hr⟩ := force_true hr
    · exact absurd h0 (by simp)
    have hb := hL (Nat.land h 1048575)
    obtain ⟨x, hx, hcx, hvx⟩ := hp _ (Nat.le_of_ble_eq_true h1) (.inr (by omega))
    rw [hc] at hcx hb
    have hFx : F.testBit x = false := by
      by_contra hne
      rw [hF x hx (by simpa using hne)] at hvx
      exact absurd hvx (by simp)
    have tb : ∀ y, (Nat.xor (Nat.succ c) (Nat.land (Nat.succ c) F)).testBit y = ((c + 1).testBit y && !F.testBit y) := by
      intro y
      change ((c + 1) ^^^ ((c + 1) &&& F)).testBit y = _
      rw [Nat.testBit_xor, Nat.testBit_and]
      cases (c + 1).testBit y <;> cases F.testBit y <;> rfl
    obtain ⟨h0, -⟩ | ⟨r, hrr, hr⟩ := force_true hr
    · have := tb x
      rw [h0, hcx, hFx] at this
      exact absurd this (by simp)
    rw [hrr] at tb
    obtain ⟨h2, hr⟩ := andK_true hr
    obtain ⟨k, hk⟩ : ∃ k, r + 1 = 2 ^ k := ⟨_, (Nat.eq_of_beq_eq_true h2).symm⟩
    have hkx : k = x := by
      have := tb x
      rw [hk, hcx, hFx, Nat.testBit_two_pow] at this
      simpa using this
    subst hkx
    refine ih _ _ (fun y hy hyF => ?_) hr
    change (F ||| ((r + 1) <<< V ||| (r + 1) >>> V)).testBit y = true at hyF
    rw [hk, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow,
      Nat.testBit_two_pow] at hyF
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hyF
    obtain hyF | ⟨h3, h4⟩ | h4 := hyF
    · exact hF y hy hyF
    · have : k < V := by omega
      simp only [val, this, ite_true] at hvx
      simp only [val, show ¬ y < V by omega, ite_false, ← h4, hvx, Bool.not_true]
    · have : ¬ k < V := by omega
      simp only [val, this, ite_false, Bool.not_eq_true'] at hvx
      rw [show k - V = y by omega] at hvx
      simp only [val, show y < V by omega, ite_true, hvx]

theorem Upto.succ (hp : Upto V a L i) (h : Holds V a (L i)) : Upto V a L (i + 1) := by
  intro j hj hne
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · exact hp j hj hne
  · exact h

theorem go_sound (hL : ∀ j, L j < 2 ^ (2 * V)) {n : ℕ} {hs : List ℕ} :
    ∀ {i}, go V L n hs i = true → Upto V a L i → Upto V a L n := by
  induction hs with
  | nil => intro i h hp; exact Nat.eq_of_beq_eq_true h ▸ hp
  | cons h hs ih =>
    intro i hg hp
    obtain ⟨h1, h2⟩ := andK_true hg
    refine ih h2 (hp.succ ?_)
    by_contra hn
    refine rup_sound hL hp _ _ _ (fun x hx hb => ?_) h1
    by_contra hv
    exact hn ⟨x, hx, hb, by simpa using hv⟩

theorem mask_holds {c : List (ℕ × Bool)} (hV : ∀ l ∈ c, l.1 < V) (h : ∃ l ∈ c, a l.1 = l.2) : Holds V a (mask V c) := by
  induction c with
  | nil => simp at h
  | cons l c ih =>
    have e : ∀ x, (mask V (l :: c)).testBit x = ((1 <<< (bif l.2 then l.1 else V + l.1)).testBit x || (mask V c).testBit x) :=
      fun x => Nat.testBit_or ..
    obtain ⟨l', hl, ha⟩ := h
    rcases List.mem_cons.1 hl with rfl | hl
    · have hv := hV l' (by simp)
      refine ⟨bif l'.2 then l'.1 else V + l'.1, ?_, ?_, ?_⟩
      · cases l'.2 <;> simp <;> omega
      · rw [e, Nat.testBit_shiftLeft]; simp
      · cases hb : l'.2 <;> simp [val, hv, ha, hb]
    · obtain ⟨x, hx, h1, h2⟩ := ih (fun l hl => hV l (by simp [hl])) ⟨l', hl, ha⟩
      exact ⟨x, hx, by rw [e, h1, Bool.or_true], h2⟩

theorem init_sound {n : ℕ} {cs : List (List (ℕ × Bool))} (ha : ∀ c ∈ cs, ∃ l ∈ c, a l.1 = l.2) :
    ∀ {i}, init V L n cs i = true → Upto V a L i → Upto V a L n := by
  induction cs with
  | nil => intro i h hp; exact Nat.eq_of_beq_eq_true h ▸ hp
  | cons c cs ih =>
    intro i h hp
    obtain ⟨h1, h⟩ := andK_true h
    obtain ⟨h2, h3⟩ := andK_true h
    have h2 := Nat.eq_of_beq_eq_true h2
    refine ih (fun c hc => ha c (by simp [hc])) h3 (hp.succ (h2 ▸ mask_holds (fun l hl => ?_) (ha c (by simp))))
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 h1 l hl)

end

/-! ## Certificates for the steps of a table -/

/-- Clauses `i, …, n - 1` of `D` follow from the earlier ones. -/
def Follow (V w M : ℕ) (D : Tree) (i n : ℕ) : Prop := ∀ a, Upto V a (look w M D) i → Upto V a (look w M D) n

theorem Follow.trans {V w M : ℕ} {D : Tree} {i j n : ℕ} (h1 : Follow V w M D i j) (h2 : Follow V w M D j n) :
    Follow V w M D i n := fun a h => h2 a (h1 a h)

theorem look_lt {V w M : ℕ} {D : Tree} (hM : Nat.ble (M + 1) (2 ^ (2 * V)) = true) (j : ℕ) : look w M D j < 2 ^ (2 * V) :=
  (look_le w M D j).trans_lt (Nat.le_of_ble_eq_true hM)

/-- A part of a certificate, checked by evaluation. -/
theorem follow_of_go {V w M i n : ℕ} {D : Tree} (hs : List ℕ) (hM : Nat.ble (M + 1) (2 ^ (2 * V)) = true)
    (h : go V (look w M D) n hs i = true) : Follow V w M D i n := fun _ => go_sound (look_lt hM) h

/-- The clauses of step `i` of a table. -/
def stepClauses (C : List ℕ) (T : List Entry) (i : ℕ) : List (List (ℕ × Bool)) :=
  let e := T.getD i (0, 0, 0, 0)
  clauses (win C e.1 e.2.1) (e.2.2.1 - 1) (lems (T.take i) e.1 e.2.1) e.2.2.2

/-- If the tree starts with the clauses of step `i`, all others follow, and the last one is empty, then the step holds. -/
theorem step_of_follow {C : List ℕ} {T : List Entry} {i V w M m n : ℕ} {D : Tree}
    (hs : (decide (1 ≤ (T.getD i (0, 0, 0, 0)).2.2.1) &&
      decide ((T.getD i (0, 0, 0, 0)).2.2.2 < (T.getD i (0, 0, 0, 0)).2.1) &&
      decide ((T.getD i (0, 0, 0, 0)).1 + (T.getD i (0, 0, 0, 0)).2.1 ≤ C.length)) = true)
    (h0 : look w M D 0 = 0) (hi : init V (look w M D) (m + 1) (stepClauses C T i) 1 = true)
    (hf : Follow V w M D (m + 1) (n + 2)) (hn : look w M D (n + 1) = 0) : Step C T i := by
  intro hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  have hl : (win C (T.getD i (0, 0, 0, 0)).1 (T.getD i (0, 0, 0, 0)).2.1).length = (T.getD i (0, 0, 0, 0)).2.1 := by
    simp only [win, List.length_take, List.length_drop]; omega
  rw [Claim, ← Nat.sub_add_cancel h1]
  refine need_of_unsat (lems_ok hp) (by rw [hl]; exact h2) (CNF.unsat_iff_not_sat.2 fun a ha => ?_)
  have key : ∀ c ∈ stepClauses C T i, ∃ l ∈ c, a l.1 = l.2 := by
    intro c hc
    by_contra hn
    refine CNF.Clause.not_sat_iff_forall_mem_ne.2 (fun l hl => ?_) (CNF.sat_iff_all_mem_sat.1 ha (CNF.Clause.ofLiterals c) ?_)
    · rw [← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals] at hl
      exact fun he => hn ⟨l, hl, he⟩
    · rw [CNF.Internal.mem_iff, enc, List.mem_toArray]
      exact List.mem_map_of_mem hc
  have h1 : Upto V a (look w M D) 1 := by
    intro j hj hne
    obtain rfl : j = 0 := by omega
    exact absurd h0 (by simpa using hne)
  obtain ⟨x, -, hx, -⟩ := hf a (init_sound key hi h1) (n + 1) (by omega) (.inl (by omega))
  rw [hn, Nat.zero_testBit] at hx
  exact absurd hx (by simp)

end Grt.Ker
