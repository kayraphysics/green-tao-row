module

public import GreenTao.OneChain

@[expose] public section

/-!
# Splitting a hard step into cases

The members at the positions `br` are red, blue or deleted. A hard step is proved by one refutation for each case.
-/

namespace Grt.Win

open Std.Sat Std.Tactic.BVDecide

/-- All words of length `n` over red, blue, deleted. -/
def words : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => ([0, 1, 2] : List (Fin 3)).flatMap fun c => (words n).map (c :: ·)

theorem mem_words : ∀ l : List (Fin 3), l ∈ words l.length
  | [] => by simp [words]
  | c :: r => by
    have := mem_words r
    simp only [words, List.length_cons, List.mem_flatMap, List.mem_map]
    exact ⟨c, by fin_cases c <;> simp, r, this, rfl⟩

/-- Unit clauses: member `i` has type `c`. -/
def unitCl (n i : ℕ) (c : Fin 3) : List (List (ℕ × Bool)) :=
  [[(i, decide (c = 0))], [(n + i, decide (c = 1))], [(2 * n + i, decide (c = 2))]]

def cubeCl (n : ℕ) (br : List ℕ) (q : List (Fin 3)) : List (List (ℕ × Bool)) :=
  (br.zip q).flatMap fun x => unitCl n x.1 x.2

def encQ (Q : List ℕ) (t : ℕ) (L : List (ℕ × ℕ × ℕ)) (k : ℕ) (br : List ℕ) (q : List (Fin 3)) : CNF ℕ :=
  ⟨((clauses Q t L k ++ cubeCl Q.length br q).map CNF.Clause.ofLiterals).toArray⟩

theorem cube_sat {Q : List ℕ} {t : ℕ} {χ : ℕ → Fin 3} {br : List ℕ} (hb : ∀ i ∈ br, i < Q.length) :
    ∀ cl ∈ cubeCl Q.length br (br.map fun i => χ (Q.getD i 0)), ∃ l ∈ cl, assign Q t χ l.1 = l.2 := by
  intro cl hcl
  simp only [cubeCl, List.mem_flatMap] at hcl
  obtain ⟨⟨i, c⟩, hz, hcl⟩ := hcl
  have hic : i ∈ br ∧ c = χ (Q.getD i 0) := by
    rw [List.zip_map_right, List.mem_map] at hz
    obtain ⟨⟨x, y⟩, hxy, he⟩ := hz
    simp only [Prod.map, id, Prod.mk.injEq] at he
    have h1 := List.of_mem_zip hxy
    have h2 : x = y := by
      rw [List.zip_eq_zipWith, List.zipWith_self, List.mem_map] at hxy
      obtain ⟨z, -, hz⟩ := hxy
      simp only [Prod.mk.injEq] at hz
      exact hz.1.symm.trans hz.2
    exact ⟨he.1 ▸ h1.1, by rw [← he.2, ← he.1, h2]⟩
  obtain ⟨hi, rfl⟩ := hic
  have hi := hb i hi
  simp only [unitCl, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact ⟨_, List.mem_singleton.2 rfl, assign_red hi⟩
  · exact ⟨_, List.mem_singleton.2 rfl, assign_blue hi⟩
  · exact ⟨_, List.mem_singleton.2 rfl, assign_del hi⟩

/-- **Key step with cases.** -/
theorem need_of_unsat_cubes {Q : List ℕ} {t k : ℕ} {L : List (ℕ × ℕ × ℕ)} {br : List ℕ}
    (hL : ∀ f ∈ L, Need (win Q f.1 f.2.1) f.2.2) (hk : k < Q.length) (hb : ∀ i ∈ br, i < Q.length)
    (hu : ∀ q ∈ words br.length, (encQ Q t L k br q).Unsat) : Need Q (t + 1) := by
  have key : ∀ χ, Valid Q χ → χ (Q.getD k 0) ≠ 1 → t + 1 ≤ del Q χ := by
    intro χ hv hne
    by_contra hlt
    have hq := hu (br.map fun i => χ (Q.getD i 0)) (by simpa using mem_words (br.map fun i => χ (Q.getD i 0)))
    refine CNF.unsat_iff_not_sat.1 hq (assign Q t χ) (CNF.sat_of_all_mem_sat fun c hc => ?_)
    rw [CNF.Internal.mem_iff] at hc
    simp only [encQ, List.mem_toArray, List.mem_map] at hc
    obtain ⟨cl, hcl, rfl⟩ := hc
    obtain ⟨l, hl, he⟩ := (List.mem_append.1 hcl).elim (clauses_sat hv (by omega) hL hk hne cl) (cube_sat hb cl)
    exact CNF.Clause.sat_of_mem_of_eq
      (by rw [← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals]; exact hl) he
  intro χ hv
  by_cases hb : χ (Q.getD k 0) = 1
  · have := key _ hv.sw (by simp only [hb]; decide)
    simpa only [del, sw_two] using this
  · exact key χ hv hb

/-- CNF for case number `c` of entry `i`. -/
def caseCnf (C : List ℕ) (T : List Entry) (i : ℕ) (br : List ℕ) (c : ℕ) : CNF ℕ :=
  let e := T.getD i (0, 0, 0, 0)
  encQ (win C e.1 e.2.1) (e.2.2.1 - 1) (lems (T.take i) e.1 e.2.1) e.2.2.2 br ((words br.length).getD c [])

/-- The side conditions of a step with cases. -/
def sideOK (C : List ℕ) (T : List Entry) (i : ℕ) (br : List ℕ) : Bool :=
  let e := T.getD i (0, 0, 0, 0)
  decide (1 ≤ e.2.2.1) && decide (e.2.2.2 < e.2.1) && decide (e.1 + e.2.1 ≤ C.length) &&
    br.all fun j => decide (j < e.2.1)

theorem step_of_cases {C : List ℕ} {T : List Entry} {i : ℕ} {br : List ℕ} (h : sideOK C T i br = true)
    (hu : ∀ c < (words br.length).length, (caseCnf C T i br c).Unsat) : Step C T i := by
  intro hp
  simp only [sideOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hl : (win C (T.getD i (0, 0, 0, 0)).1 (T.getD i (0, 0, 0, 0)).2.1).length = (T.getD i (0, 0, 0, 0)).2.1 := by
    simp only [win, List.length_take, List.length_drop]; omega
  have := need_of_unsat_cubes (br := br) (lems_ok hp) (by rw [hl]; exact h2) (by rw [hl]; exact h4) (fun q hq => by
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hq
    have e : (words br.length).getD c [] = (words br.length)[c] := by
      rw [List.getD, List.getElem?_eq_getElem hc, Option.getD_some]
    have := hu c hc
    simp only [caseCnf, e] at this
    exact this)
  rwa [Nat.sub_add_cancel h1] at this

theorem unsat_of_cert {f : CNF ℕ} {cert : String} (h : Reflect.verifyCert f cert = true) : f.Unsat :=
  Reflect.verifyCert_correct _ _ h

end Grt.Win
