module

public import GreenTao.RowDefs

@[expose] public section

/-!
# The version for the kernel: `m ≤ 12`

These values need only 105 of the 276 steps of the table `T`, and the proofs of these steps are small.
The selected steps form a table `TK` of their own. A step uses only earlier windows that lie inside its own window,
and all of those are selected too. So the formulas, and the certificates, are the same as for `T`.
-/

set_option maxRecDepth 20000

namespace Grt.Row

open Grt.Win

/-- Positions in `T` of the selected steps. -/
def UK : List ℕ := [0, 2, 3, 5, 6, 7, 9, 10, 11, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 59, 60, 61, 62, 63, 64, 68, 69, 70, 75, 76, 82, 83, 84, 85, 89, 90, 91, 92, 93, 97, 98, 105, 106, 107, 113, 114, 115, 116, 117, 127, 128, 129, 139, 140, 146, 147, 155, 163, 172, 173, 181, 196, 203, 223, 225, 226, 234, 237, 238, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 256]
/-- The table of the selected steps. -/
def TK : List Entry := UK.map fun i => T.getD i (0, 0, 0, 0)
/-- For each `m`: the value `N`, and the entry of `TK` that proves the upper bound. -/
def JK : List (ℕ × ℕ) := [(23, 20), (31, 53), (39, 76), (41, 79), (47, 83), (53, 86), (55, 90), (60, 92), (62, 94), (67, 98), (71, 100), (73, 102), (82, 104)]

/-- The entry of `TK` used for `m`. -/
def entK (m : ℕ) : Entry := TK.getD (JK.getD m (0, 0)).2 (0, 0, 0, 0)

theorem JK_ok : ∀ m < 13, (JK.getD m (0, 0)).1 = (J.getD m (0, 0)).1 ∧ (JK.getD m (0, 0)).2 < 105 ∧
    m + 1 ≤ (entK m).2.2.1 ∧
    (win C (entK m).1 (entK m).2.1).all (fun x => (PL.take (J.getD m (0, 0)).1).contains x) = true ∧
    (win C (entK m).1 (entK m).2.1).Nodup := by decide +kernel

/-- The values for `m ≤ 12`, if every selected step holds. -/
theorem main_kernel (h : ∀ i < 105, Step C TK i) {m : ℕ} (hm : m < 13) :
    IsLeast {n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col} (J.getD m (0, 0)).1 := by
  have hl : TK.length = 105 := by decide +kernel
  have hn := (J_ok m (by omega)).1
  obtain ⟨-, hi, hw, hs, hd⟩ := JK_ok m hm
  have hc := colOK_sound (wit_ok m (by omega))
  rw [← P_eq (by omega)] at hc
  have he : entK m ∈ TK := by
    rw [entK, List.getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
  refine isLeast_of_entry (hl ▸ h) he hw (fun x hx => ?_) hd hc.1 hc.2
  rw [P_eq hn]
  simpa using List.all_eq_true.1 hs x hx

end Grt.Row
