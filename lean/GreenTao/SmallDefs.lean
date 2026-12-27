module

public import GreenTao.RowDefs

@[expose] public section

/-!
# The small version: `m ≤ 15`

These values need only 140 of the 276 steps of the table `T`, and the proofs of these steps are small.
The selected steps form a table `TS` of their own. A step uses only earlier windows that lie inside its own window,
and all of those are selected too. So the formulas, and the certificates, are the same as for `T`.
-/

set_option maxRecDepth 20000

namespace Grt.Row

open Grt.Win

/-- Positions in `T` of the selected steps. -/
def U : List ℕ := [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 74, 75, 76, 77, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 97, 98, 99, 105, 106, 107, 111, 112, 113, 114, 115, 116, 117, 118, 119, 127, 128, 129, 132, 138, 139, 140, 145, 146, 147, 154, 155, 156, 157, 162, 163, 164, 165, 172, 173, 174, 175, 180, 181, 186, 187, 196, 203, 223, 225, 226, 234, 237, 238, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262]
/-- The table of the selected steps. -/
def TS : List Entry := U.map fun i => T.getD i (0, 0, 0, 0)
/-- For each `m`: the value `N`, and the entry of `TS` that proves the upper bound. -/
def JS : List (ℕ × ℕ) := [(23, 22), (31, 60), (39, 93), (41, 100), (47, 111), (53, 114), (55, 118), (60, 120), (62, 122), (67, 126), (71, 128), (73, 130), (82, 133), (83, 136), (86, 138), (88, 139)]

/-- The entry of `TS` used for `m`. -/
def entS (m : ℕ) : Entry := TS.getD (JS.getD m (0, 0)).2 (0, 0, 0, 0)

theorem JS_ok : ∀ m < 16, (JS.getD m (0, 0)).1 = (J.getD m (0, 0)).1 ∧ (JS.getD m (0, 0)).2 < 140 ∧
    m + 1 ≤ (entS m).2.2.1 ∧
    (win C (entS m).1 (entS m).2.1).all (fun x => (PL.take (J.getD m (0, 0)).1).contains x) = true ∧
    (win C (entS m).1 (entS m).2.1).Nodup := by decide +kernel

/-- The values for `m ≤ 15`, if every selected step holds. -/
theorem main_small (h : ∀ i < 140, Step C TS i) {m : ℕ} (hm : m < 16) :
    IsLeast {n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col} (J.getD m (0, 0)).1 := by
  have hl : TS.length = 140 := by decide +kernel
  have hn := (J_ok m (by omega)).1
  obtain ⟨-, hi, hw, hs, hd⟩ := JS_ok m hm
  have hc := colOK_sound (wit_ok m (by omega))
  rw [← P_eq (by omega)] at hc
  have he : entS m ∈ TS := by
    rw [entS, List.getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
  refine isLeast_of_entry (hl ▸ h) he hw (fun x hx => ?_) hd hc.1 hc.2
  rw [P_eq hn]
  simpa using List.all_eq_true.1 hs x hx

end Grt.Row
