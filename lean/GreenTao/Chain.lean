module

public import GreenTao.Bridge

@[expose] public section

/-!
# Chains of windows

A table `T` lists windows `(p, l, w, k)` of a list `C`: at least `w` of the `l` members from position `p` on must go.
Entry `i` is checked by an unsatisfiability proof that may use the earlier entries contained in its window.
-/

namespace Grt.Win

open Std.Sat Std.Tactic.BVDecide

abbrev Entry := ℕ × ℕ × ℕ × ℕ

theorem win_win {Q : List ℕ} {p l p' l' : ℕ} (h1 : p ≤ p') (h2 : p' + l' ≤ p + l) :
    win (win Q p l) (p' - p) l' = win Q p' l' := by
  simp only [win, List.drop_take, List.drop_drop, List.take_take]
  rw [show p + (p' - p) = p' by omega, show min l' (l - (p' - p)) = l' by omega]

/-- Earlier entries that lie inside the window `(p, l)`, relative to it. -/
def lems (T : List Entry) (p l : ℕ) : List (ℕ × ℕ × ℕ) :=
  (T.filter fun e => decide (p ≤ e.1) && decide (e.1 + e.2.1 ≤ p + l)).map fun e => (e.1 - p, e.2.1, e.2.2.1)

def stepCnf (C : List ℕ) (T : List Entry) (i : ℕ) : CNF ℕ :=
  let e := T.getD i (0, 0, 0, 0)
  enc (win C e.1 e.2.1) (e.2.2.1 - 1) (lems (T.take i) e.1 e.2.1) e.2.2.2

def stepOK (C : List ℕ) (T : List Entry) (i : ℕ) (cert : String) : Bool :=
  let e := T.getD i (0, 0, 0, 0)
  decide (1 ≤ e.2.2.1) && decide (e.2.2.2 < e.2.1) && decide (e.1 + e.2.1 ≤ C.length) &&
    Reflect.verifyCert (stepCnf C T i) cert

/-- What entry `i` claims. -/
def Claim (C : List ℕ) (e : Entry) : Prop := Need (win C e.1 e.2.1) e.2.2.1

def Step (C : List ℕ) (T : List Entry) (i : ℕ) : Prop :=
  (∀ e ∈ T.take i, Claim C e) → Claim C (T.getD i (0, 0, 0, 0))

theorem lems_ok {C : List ℕ} {T : List Entry} {p l : ℕ} (h : ∀ e ∈ T, Claim C e) :
    ∀ f ∈ lems T p l, Need (win (win C p l) f.1 f.2.1) f.2.2 := by
  intro f hf
  simp only [lems, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨e, ⟨he, h1, h2⟩, rfl⟩ := hf
  rw [win_win h1 h2]; exact h e he

theorem step_of_ok {C : List ℕ} {T : List Entry} {i : ℕ} {cert : String} (h : stepOK C T i cert = true) :
    Step C T i := by
  intro hp
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hl : (win C (T.getD i (0, 0, 0, 0)).1 (T.getD i (0, 0, 0, 0)).2.1).length = (T.getD i (0, 0, 0, 0)).2.1 := by
    simp only [win, List.length_take, List.length_drop]; omega
  have := need_of_unsat (lems_ok hp) (by rw [hl]; exact h2) (Reflect.verifyCert_correct _ _ h4)
  rwa [Nat.sub_add_cancel h1] at this

/-- All steps together prove every entry. -/
theorem claims_of_steps {C : List ℕ} {T : List Entry} (h : ∀ i < T.length, Step C T i) : ∀ e ∈ T, Claim C e := by
  have key : ∀ i ≤ T.length, ∀ e ∈ T.take i, Claim C e := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi e he
      rw [List.take_add_one, List.mem_append] at he
      rcases he with he | he
      · exact ih (by omega) e he
      · have := h i (by omega) (ih (by omega))
        rw [List.getElem?_eq_getElem (by omega)] at he
        simp only [Option.toList_some, List.mem_singleton] at he
        rw [List.getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
        exact he ▸ this
  intro e he
  exact key T.length le_rfl e (by rwa [List.take_length])

/-! ## Colourings given by lists -/

/-- Colouring with red set `R` and blue set `B`; everything else is deleted. -/
def chiOf (R B : List ℕ) (x : ℕ) : Fin 3 := if mem (mask R) x then 0 else if mem (mask B) x then 1 else 2

def colOK (R B Q : List ℕ) (m : ℕ) : Bool :=
  no3AP R (mask R) && no3AP B (mask B) && decide (Q.countP (fun x => !mem (mask R) x && !mem (mask B) x) ≤ m)

theorem chiOf_zero {R B : List ℕ} {x : ℕ} (h : chiOf R B x = 0) : x ∈ R := by
  unfold chiOf at h
  split_ifs at h with h1 h2
  · exact (mem_mask_iff rfl).1 h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem chiOf_one {R B : List ℕ} {x : ℕ} (h : chiOf R B x = 1) : x ∈ B := by
  unfold chiOf at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact (mem_mask_iff rfl).1 h2
  · exact absurd h (by decide)

theorem colOK_sound {R B Q : List ℕ} {m : ℕ} (h : colOK R B Q m = true) :
    Valid Q (chiOf R B) ∧ del Q (chiOf R B) ≤ m := by
  simp only [colOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hR, hB⟩, hd⟩ := h
  refine ⟨fun x _ y _ z _ hlt he h1 h2 => ?_, le_trans (le_of_eq ?_) hd⟩
  · have three : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    have ey : y = x + (y - x) := by omega
    have ez : z = x + 2 * (y - x) := by omega
    rcases three (chiOf R B x) with h0 | h0 | h0
    · exact (no3AP_sound rfl hR (a := x) (d := y - x) (by omega) (chiOf_zero h0)
        (ey ▸ chiOf_zero (h1 ▸ h0)) (ez ▸ chiOf_zero (h2 ▸ h1 ▸ h0))).elim
    · exact (no3AP_sound rfl hB (a := x) (d := y - x) (by omega) (chiOf_one h0)
        (ey ▸ chiOf_one (h1 ▸ h0)) (ez ▸ chiOf_one (h2 ▸ h1 ▸ h0))).elim
    · exact h0
  · refine List.countP_congr fun x _ => ?_
    unfold chiOf
    split_ifs with h1 h2 <;> simp_all

end Grt.Win
