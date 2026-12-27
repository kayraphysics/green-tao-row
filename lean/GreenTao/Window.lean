module

public import GreenTao.Basic
public import Std.Tactic.BVDecide

@[expose] public section

/-!
# Windows of numbers: how many must be deleted?

A colouring `χ : ℕ → Fin 3` marks a number red (`0`), blue (`1`) or deleted (`2`).
`Need Q w` says: every colouring of the list `Q` without a one-coloured 3-term progression deletes at least `w` of its members.
`enc Q t L k` is a CNF that is satisfiable whenever `Q` can be coloured with at most `t` deletions.
Its clauses may use facts `L` already known about shorter windows of `Q`.
The idea of chaining windows of the two classes modulo 6 is due to D. Bentley (van-der-waerden-rows, 2026).
-/

namespace Grt.Win

open Std.Sat Std.Tactic.BVDecide

/-- No progression `x < y < z` inside `Q` is entirely red or entirely blue. -/
def Valid (Q : List ℕ) (χ : ℕ → Fin 3) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, x < y → x + z = 2 * y → χ x = χ y → χ y = χ z → χ x = 2

/-- Number of deleted members of `Q`. -/
def del (Q : List ℕ) (χ : ℕ → Fin 3) : ℕ := Q.countP fun x => χ x == 2

/-- Every valid colouring of `Q` deletes at least `w` members. -/
def Need (Q : List ℕ) (w : ℕ) : Prop := ∀ χ, Valid Q χ → w ≤ del Q χ

/-- The window of `Q` that starts at position `p` and has length `l`. -/
def win (Q : List ℕ) (p l : ℕ) : List ℕ := (Q.drop p).take l

theorem Valid.sub {Q R : List ℕ} {χ : ℕ → Fin 3} (h : Valid Q χ) (hs : ∀ x ∈ R, x ∈ Q) : Valid R χ :=
  fun x hx y hy z hz => h x (hs x hx) y (hs y hy) z (hs z hz)

theorem win_sub {Q : List ℕ} {p l x : ℕ} (h : x ∈ win Q p l) : x ∈ Q :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-! ## The encoding -/

/-- Index triples of the 3-term progressions of `Q`. -/
def aps (Q : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range Q.length).flatMap fun i => (List.range Q.length).flatMap fun j =>
    if Q.getD i 0 < Q.getD j 0 then
      ((List.range Q.length).filter fun k => Q.getD i 0 + Q.getD k 0 == 2 * Q.getD j 0).map fun k => (i, j, k)
    else []

theorem aps_spec {Q : List ℕ} {i j k : ℕ} (h : (i, j, k) ∈ aps Q) :
    i < Q.length ∧ j < Q.length ∧ k < Q.length ∧ Q.getD i 0 < Q.getD j 0 ∧
      Q.getD i 0 + Q.getD k 0 = 2 * Q.getD j 0 := by
  simp only [aps, List.mem_flatMap, List.mem_range] at h
  obtain ⟨i', hi, j', hj, h⟩ := h
  split_ifs at h with hlt
  · simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq, Prod.mk.injEq] at h
    obtain ⟨k', ⟨hk, he⟩, rfl, rfl, rfl⟩ := h
    exact ⟨hi, hj, hk, hlt, he⟩
  · simp at h

/-- Variable "at least `j` of the first `i` members are deleted". -/
def cv (n t i j : ℕ) : ℕ := 3 * n + (t + 2) * i + j

/-- Clauses. Red `i`, blue `n+i`, deleted `2n+i`, counters `cv`; facts `(p, l, w)`; member `k` is not blue. -/
def clauses (Q : List ℕ) (t : ℕ) (L : List (ℕ × ℕ × ℕ)) (k : ℕ) : List (List (ℕ × Bool)) :=
  let n := Q.length
  let A := aps Q
  (List.range n).map (fun i => [(i, true), (n + i, true), (2 * n + i, true)]) ++
  A.map (fun x => [(x.1, false), (x.2.1, false), (x.2.2, false)]) ++
  A.map (fun x => [(n + x.1, false), (n + x.2.1, false), (n + x.2.2, false)]) ++
  (List.range (n + 1)).map (fun i => [(cv n t i 0, true)]) ++
  (List.range (t + 1)).map (fun j => [(cv n t 0 (j + 1), false)]) ++
  [[(cv n t n (t + 1), false)], [(n + k, false)]] ++
  (List.range n).flatMap (fun i => (List.range (t + 2)).flatMap fun j =>
    [[(cv n t i j, false), (cv n t (i + 1) j, true)],
     [(cv n t (i + 1) j, false), (2 * n + i, true), (cv n t i j, true)]]) ++
  (List.range n).flatMap (fun i => (List.range (t + 1)).flatMap fun j =>
    [[(2 * n + i, false), (cv n t i j, false), (cv n t (i + 1) (j + 1), true)],
     [(cv n t (i + 1) (j + 1), false), (cv n t i j, true)]]) ++
  L.flatMap (fun f => (List.range (t + 2)).map fun j =>
    if j + f.2.2 ≤ t + 1 then [(cv n t f.1 j, false), (cv n t (f.1 + f.2.1) (j + f.2.2), true)]
    else [(cv n t f.1 j, false)])

def enc (Q : List ℕ) (t : ℕ) (L : List (ℕ × ℕ × ℕ)) (k : ℕ) : CNF ℕ :=
  ⟨((clauses Q t L k).map CNF.Clause.ofLiterals).toArray⟩

/-! ## Soundness -/

/-- The assignment that belongs to a colouring. -/
def assign (Q : List ℕ) (t : ℕ) (χ : ℕ → Fin 3) (v : ℕ) : Bool :=
  let n := Q.length
  if v < n then decide (χ (Q.getD v 0) = 0)
  else if v < 2 * n then decide (χ (Q.getD (v - n) 0) = 1)
  else if v < 3 * n then decide (χ (Q.getD (v - 2 * n) 0) = 2)
  else decide ((v - 3 * n) % (t + 2) ≤ del (Q.take ((v - 3 * n) / (t + 2))) χ)

section
variable {Q : List ℕ} {t : ℕ} {χ : ℕ → Fin 3}

theorem assign_red {i : ℕ} (h : i < Q.length) :
    assign Q t χ i = decide (χ (Q.getD i 0) = 0) := by simp only [assign, h, ite_true]
theorem assign_blue {i : ℕ} (h : i < Q.length) :
    assign Q t χ (Q.length + i) = decide (χ (Q.getD i 0) = 1) := by
  simp only [assign]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show Q.length + i - Q.length = i by omega]
theorem assign_del {i : ℕ} (h : i < Q.length) :
    assign Q t χ (2 * Q.length + i) = decide (χ (Q.getD i 0) = 2) := by
  simp only [assign]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * Q.length + i - 2 * Q.length = i by omega]
theorem assign_cv {i j : ℕ} (h : j < t + 2) :
    assign Q t χ (cv Q.length t i j) = decide (j ≤ del (Q.take i) χ) := by
  have e : cv Q.length t i j - 3 * Q.length = (t + 2) * i + j := by unfold cv; omega
  simp only [assign, e]
  rw [ite_eq_right (by unfold cv; omega), ite_eq_right (by unfold cv; omega), ite_eq_right (by unfold cv; omega),
    Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]

theorem del_take_succ {i : ℕ} (h : i < Q.length) :
    del (Q.take (i + 1)) χ = del (Q.take i) χ + if χ (Q.getD i 0) = 2 then 1 else 0 := by
  rw [del, List.take_add_one, List.countP_append, ← del]
  simp [List.getElem?_eq_getElem h, List.countP_cons]

theorem del_take_le (i : ℕ) : del (Q.take i) χ ≤ del Q χ :=
  List.Sublist.countP_le (List.take_sublist i Q)

theorem del_win (p l : ℕ) : del (Q.take (p + l)) χ = del (Q.take p) χ + del (win Q p l) χ := by
  rw [del, List.take_add, List.countP_append]; rfl

theorem getD_mem {i : ℕ} (h : i < Q.length) : Q.getD i 0 ∈ Q := by
  simp [List.getD, List.getElem?_eq_getElem h]

/-- A valid colouring with at most `t` deletions satisfies every clause. -/
theorem clauses_sat {L : List (ℕ × ℕ × ℕ)} {k : ℕ} (hv : Valid Q χ) (hd : del Q χ ≤ t)
    (hL : ∀ f ∈ L, Need (win Q f.1 f.2.1) f.2.2) (hk : k < Q.length) (hb : χ (Q.getD k 0) ≠ 1) :
    ∀ cl ∈ clauses Q t L k, ∃ l ∈ cl, assign Q t χ l.1 = l.2 := by
  intro cl hcl
  simp only [clauses, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with (((((((⟨i, hi, rfl⟩ | ⟨⟨i, j, k⟩, hm, rfl⟩) | ⟨⟨i, j, k⟩, hm, rfl⟩) | ⟨i, hi, rfl⟩) |
    ⟨j, hj, rfl⟩) | (rfl | rfl)) | ⟨i, hi, j, hj, rfl | rfl⟩) | ⟨i, hi, j, hj, rfl | rfl⟩) |
    ⟨f, hf, j, hj, rfl⟩
  · have hc : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    simpa [assign_red hi, assign_blue hi, assign_del hi] using hc (χ (Q.getD i 0))
  · obtain ⟨hi, hj, hk, hlt, he⟩ := aps_spec hm
    have := hv _ (getD_mem hi) _ (getD_mem hj) _ (getD_mem hk) hlt he
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      assign_red hi, assign_red hj, assign_red hk, decide_eq_false_iff_not]
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have := this (h1.trans h2.symm) (h2.trans h3.symm)
    rw [h1] at this; exact absurd this (by decide)
  · obtain ⟨hi, hj, hk, hlt, he⟩ := aps_spec hm
    have := hv _ (getD_mem hi) _ (getD_mem hj) _ (getD_mem hk) hlt he
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      assign_blue hi, assign_blue hj, assign_blue hk, decide_eq_false_iff_not]
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have := this (h1.trans h2.symm) (h2.trans h3.symm)
    rw [h1] at this; exact absurd this (by decide)
  · exact ⟨_, List.mem_singleton.2 rfl, by simp [assign_cv]⟩
  · exact ⟨_, List.mem_singleton.2 rfl, by
      simp [assign_cv (Q := Q) (χ := χ) (i := 0) (show j + 1 < t + 2 by omega), del]⟩
  · refine ⟨_, List.mem_singleton.2 rfl, ?_⟩
    simp only [assign_cv (Q := Q) (χ := χ) (i := Q.length) (show t + 1 < t + 2 by omega),
      List.take_length, decide_eq_false_iff_not]
    omega
  · exact ⟨_, List.mem_singleton.2 rfl, by simp only [assign_blue hk, decide_eq_false_iff_not]; exact hb⟩
  · have := del_take_succ (χ := χ) hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      assign_cv hj, decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  · have := del_take_succ (χ := χ) hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      assign_cv hj, assign_del hi, decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h2 : χ (Q.getD i 0) = 2
    · exact Or.inr (Or.inl h2)
    · rw [ite_eq_right h2] at this; omega
  · have := del_take_succ (χ := χ) hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      assign_cv (show j < t + 2 by omega), assign_cv (show j + 1 < t + 2 by omega), assign_del hi,
      decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h2 : χ (Q.getD i 0) = 2
    · rw [ite_eq_left h2] at this; omega
    · exact Or.inl h2
  · have := del_take_succ (χ := χ) hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      assign_cv (show j < t + 2 by omega), assign_cv (show j + 1 < t + 2 by omega),
      decide_eq_false_iff_not, decide_eq_true_eq]
    split_ifs at this <;> omega
  · have h1 := hL f hf χ (hv.sub fun x hx => win_sub hx)
    have h2 := del_win (Q := Q) (χ := χ) f.1 f.2.1
    have h3 := del_take_le (Q := Q) (χ := χ) (f.1 + f.2.1)
    split_ifs with hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        assign_cv hj, assign_cv (show j + f.2.2 < t + 2 by omega),
        decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    · refine ⟨_, List.mem_singleton.2 rfl, ?_⟩
      simp only [assign_cv hj, decide_eq_false_iff_not]
      omega

end

/-- Exchange red and blue. -/
def sw : Fin 3 → Fin 3 := ![1, 0, 2]

theorem sw_inj : ∀ a b : Fin 3, sw a = sw b → a = b := by decide
theorem sw_two : ∀ a : Fin 3, (sw a == 2) = (a == 2) := by decide

theorem Valid.sw {Q : List ℕ} {χ : ℕ → Fin 3} (h : Valid Q χ) : Valid Q fun x => sw (χ x) := by
  intro x hx y hy z hz hlt he h1 h2
  have := h x hx y hy z hz hlt he (sw_inj _ _ h1) (sw_inj _ _ h2)
  simp only [this]; decide

/-- **Key step.** If the CNF is unsatisfiable, more than `t` members of `Q` must be deleted. -/
theorem need_of_unsat {Q : List ℕ} {t k : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hL : ∀ f ∈ L, Need (win Q f.1 f.2.1) f.2.2) (hk : k < Q.length) (hu : (enc Q t L k).Unsat) :
    Need Q (t + 1) := by
  have key : ∀ χ, Valid Q χ → χ (Q.getD k 0) ≠ 1 → t + 1 ≤ del Q χ := by
    intro χ hv hb
    by_contra hlt
    refine CNF.unsat_iff_not_sat.1 hu (assign Q t χ) (CNF.sat_of_all_mem_sat fun c hc => ?_)
    rw [CNF.Internal.mem_iff] at hc
    simp only [enc, List.mem_toArray, List.mem_map] at hc
    obtain ⟨cl, hcl, rfl⟩ := hc
    obtain ⟨l, hl, he⟩ := clauses_sat hv (by omega) hL hk hb cl hcl
    exact CNF.Clause.sat_of_mem_of_eq
      (by rw [← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals]; exact hl) he
  intro χ hv
  by_cases hb : χ (Q.getD k 0) = 1
  · have := key _ hv.sw (by simp only [hb]; decide)
    simpa only [del, sw_two] using this
  · exact key χ hv hb

end Grt.Win
