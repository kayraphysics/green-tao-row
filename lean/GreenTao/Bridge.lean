module

public import GreenTao.Window

@[expose] public section

/-!
# From windows to Green–Tao numbers

`kk m`: `m` colours with forbidden length 2 and two colours with forbidden length 3.
`grt(2^m;3,3)` is the least `n` for which no colouring `col : ℕ → Fin (m+2)` satisfies `Good n (kk m) col`.
-/

namespace Grt.Win

open Nat Std.Sat Std.Tactic.BVDecide

/-- Forbidden lengths: `m` times 2, then 3, 3. -/
def kk (m : ℕ) (c : Fin (m + 2)) : ℕ := if c.val < m then 2 else 3

/-- The first `n` primes. -/
noncomputable def P (n : ℕ) : List ℕ := (List.range n).map (nth Nat.Prime)

theorem mem_P {n x : ℕ} : x ∈ P n ↔ ∃ i < n, nth Nat.Prime i = x := by simp [P]

theorem nth_lt {i j : ℕ} : nth Nat.Prime i < nth Nat.Prime j ↔ i < j :=
  Nat.nth_lt_nth Nat.infinite_setOfPred_prime

theorem count_nth (i : ℕ) : Nat.count Nat.Prime (nth Nat.Prime i) = i :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i

/-- Red, blue or deleted. -/
def typ (m : ℕ) (c : Fin (m + 2)) : Fin 3 := if c.val < m then 2 else if c.val = m then 0 else 1

theorem typ_two {m : ℕ} {c : Fin (m + 2)} : typ m c = 2 ↔ c.val < m := by
  unfold typ; split_ifs <;> simp_all

theorem typ_inj {m : ℕ} {c c' : Fin (m + 2)} (h : typ m c ≠ 2) (he : typ m c = typ m c') : c = c' := by
  have h' : typ m c' ≠ 2 := he ▸ h
  rw [Ne, typ_two] at h h'
  unfold typ at he
  rw [ite_eq_right h, ite_eq_right h'] at he
  ext
  have := c.2; have := c'.2
  split_ifs at he with h1 h2 h2 <;> omega

/-- The colouring of numbers that belongs to a colouring of prime indices. -/
noncomputable def chi (m : ℕ) (col : ℕ → Fin (m + 2)) (x : ℕ) : Fin 3 := typ m (col (Nat.count Nat.Prime x))

theorem chi_nth {m : ℕ} {col : ℕ → Fin (m + 2)} (i : ℕ) : chi m col (nth Nat.Prime i) = typ m (col i) := by
  rw [chi, count_nth]

theorem valid_of_good {m n : ℕ} {col : ℕ → Fin (m + 2)} (h : Good n (kk m) col) : Valid (P n) (chi m col) := by
  intro x hx y hy z hz hlt he h1 h2
  obtain ⟨i, hi, rfl⟩ := mem_P.1 hx
  obtain ⟨j, hj, rfl⟩ := mem_P.1 hy
  obtain ⟨k, hk, rfl⟩ := mem_P.1 hz
  rw [chi_nth] at h1 h2 ⊢
  rw [chi_nth] at h1 h2
  by_contra hne
  have e1 := typ_inj hne h1
  have e2 := typ_inj (h1 ▸ hne) h2
  refine h (col i) (nth Nat.Prime i) (nth Nat.Prime j - nth Nat.Prime i) (by omega) ?_
  have hne2 : ¬ (col i).val < m := fun h => hne (typ_two.2 h)
  have hk3 : kk m (col i) = 3 := by simp [kk, hne2]
  rw [hk3]
  intro s hs
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact ⟨i, hi, by simp, rfl⟩
  · exact ⟨j, hj, by omega, e1.symm⟩
  · exact ⟨k, hk, by omega, (e1.trans e2).symm⟩

theorem two_inj {m n : ℕ} {col : ℕ → Fin (m + 2)} (h : Good n (kk m) col) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hc : (col i).val < m) (he : col i = col j) : i = j := by
  have key : ∀ x y : ℕ, x < y → y < n → (col x).val < m → col x = col y → False := by
    intro x y hxy hy hcx hxyc
    have hlt := nth_lt.2 hxy
    refine h (col x) (nth Nat.Prime x) (nth Nat.Prime y - nth Nat.Prime x) (by omega) ?_
    have hk : kk m (col x) = 2 := by simp [kk, hcx]
    rw [hk]
    intro t ht
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · exact ⟨x, by omega, by simp, rfl⟩
    · exact ⟨y, hy, by omega, hxyc.symm⟩
  rcases lt_trichotomy i j with hl | hl | hl
  · exact (key i j hl hj hc he).elim
  · exact hl
  · exact (key j i hl hi (he ▸ hc) he.symm).elim

theorem countP_range (n : ℕ) (q : ℕ → Bool) :
    (List.range n).countP q = ((Finset.range n).filter fun i => q i = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; simp [h]
    · simp [h]

theorem del_le_of_good {m n : ℕ} {col : ℕ → Fin (m + 2)} (h : Good n (kk m) col) :
    del (P n) (chi m col) ≤ m := by
  rw [del, P, List.countP_map, countP_range]
  have hcard : ((Finset.range m)).card = m := Finset.card_range m
  refine le_trans (Finset.card_le_card_of_injOn (fun i => (col i).val) ?_ ?_) hcard.le
  · intro i hi
    have := (Finset.mem_filter.1 hi).2
    simpa [chi_nth, typ_two] using this
  · intro i hi j hj he
    have hi' := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    have h2 : (col i).val < m := by simpa [chi_nth, typ_two] using hi'.2
    exact two_inj h (Finset.mem_range.1 hi'.1) (Finset.mem_range.1 hj'.1) h2 (Fin.ext he)

/-- **Upper bound.** If more than `m` members of some repetition-free `Q ⊆ P n` must go, then `P n` has no good colouring. -/
theorem not_good_of_need {m n : ℕ} {Q : List ℕ} (hq : ∀ x ∈ Q, x ∈ P n) (hn : Q.Nodup) (h : Need Q (m + 1))
    (col : ℕ → Fin (m + 2)) : ¬ Good n (kk m) col := by
  intro hg
  have h1 := h _ ((valid_of_good hg).sub hq)
  have h2 : del Q (chi m col) ≤ del (P n) (chi m col) := (List.subperm_of_subset hn hq).countP_le _
  have h3 := del_le_of_good hg
  omega

/-! ## Lower bound: from a colouring of numbers to a colouring of prime indices -/

/-- Index colouring: the deleted primes get the colours `0, 1, 2, …` in order. -/
noncomputable def colOfChi (m : ℕ) (χ : ℕ → Fin 3) (i : ℕ) : Fin (m + 2) :=
  if χ (nth Nat.Prime i) = 2 then ⟨min (del (P i) χ) m, by omega⟩
  else if χ (nth Nat.Prime i) = 0 then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩

theorem del_P_succ (i : ℕ) (χ : ℕ → Fin 3) :
    del (P (i + 1)) χ = del (P i) χ + if χ (nth Nat.Prime i) = 2 then 1 else 0 := by
  simp [del, P, List.range_succ, List.countP_append, List.countP_cons]

theorem del_P_mono {i j : ℕ} (h : i ≤ j) (χ : ℕ → Fin 3) : del (P i) χ ≤ del (P j) χ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Nat.succ_eq_add_one, del_P_succ]; omega)

theorem good_of_valid {m n : ℕ} {χ : ℕ → Fin 3} (hv : Valid (P n) χ) (hd : del (P n) χ ≤ m) :
    Good n (kk m) (colOfChi m χ) := by
  have hlt : ∀ i < n, χ (nth Nat.Prime i) = 2 → del (P i) χ < m := fun i hi h2 => by
    have h1 := del_P_succ i χ
    rw [ite_eq_left h2] at h1
    have := del_P_mono (show i + 1 ≤ n by omega) χ
    omega
  have val2 : ∀ i < n, χ (nth Nat.Prime i) = 2 → (colOfChi m χ i).val = del (P i) χ := fun i hi h2 => by
    have := hlt i hi h2
    simp only [colOfChi, h2, ite_true]; omega
  have val0 : ∀ i, χ (nth Nat.Prime i) = 0 → (colOfChi m χ i).val = m := fun i h0 => by simp [colOfChi, h0]
  have val1 : ∀ i, χ (nth Nat.Prime i) = 1 → (colOfChi m χ i).val = m + 1 := fun i h0 => by simp [colOfChi, h0]
  have three : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  intro c a d hd0 hall
  by_cases hc : c.val < m
  · -- a colour of length 2 is used at most once
    have hk : kk m c = 2 := by simp [kk, hc]
    obtain ⟨i, hi, hpi, hci⟩ := hall 0 (by omega)
    obtain ⟨j, hj, hpj, hcj⟩ := hall 1 (by omega)
    have hij : i < j := nth_lt.1 (by omega)
    have two : ∀ i < n, colOfChi m χ i = c → χ (nth Nat.Prime i) = 2 := fun i hi he => by
      rcases three (χ (nth Nat.Prime i)) with h | h | h
      · have := val0 i h; rw [he] at this; omega
      · have := val1 i h; rw [he] at this; omega
      · exact h
    have h1 := val2 i hi (two i hi hci)
    have h2 := val2 j hj (two j hj hcj)
    have h3 := del_P_succ i χ
    rw [ite_eq_left (two i hi hci)] at h3
    have h4 := del_P_mono (show i + 1 ≤ j by omega) χ
    rw [hci] at h1; rw [hcj] at h2; omega
  · have hk : kk m c = 3 := by simp [kk, hc]
    obtain ⟨i, hi, hpi, hci⟩ := hall 0 (by omega)
    obtain ⟨j, hj, hpj, hcj⟩ := hall 1 (by omega)
    obtain ⟨k, hk', hpk, hck⟩ := hall 2 (by omega)
    have ne2 : ∀ i < n, colOfChi m χ i = c → χ (nth Nat.Prime i) ≠ 2 := fun i hi he h => by
      have h1 := val2 i hi h; have h2 := hlt i hi h; rw [he] at h1; omega
    have same : ∀ i < n, ∀ j < n, colOfChi m χ i = c → colOfChi m χ j = c →
        χ (nth Nat.Prime i) = χ (nth Nat.Prime j) := fun i hi j hj h1 h2 => by
      have n1 := ne2 i hi h1; have n2 := ne2 j hj h2
      rcases three (χ (nth Nat.Prime i)) with h | h | h <;> rcases three (χ (nth Nat.Prime j)) with h' | h' | h'
      all_goals first
        | exact h.trans h'.symm
        | exact absurd h n1
        | exact absurd h' n2
        | (have a1 := val0 i h; have a2 := val1 j h'; rw [h1] at a1; rw [h2] at a2; omega)
        | (have a1 := val1 i h; have a2 := val0 j h'; rw [h1] at a1; rw [h2] at a2; omega)
    exact ne2 i hi hci (hv _ (mem_P.2 ⟨i, hi, rfl⟩) _ (mem_P.2 ⟨j, hj, rfl⟩) _ (mem_P.2 ⟨k, hk', rfl⟩)
      (by omega) (by omega) (same i hi j hj hci hcj) (same j hj k hk' hcj hck))

/-- `grt(2^m;3,3) = N` from an upper and a lower bound. -/
theorem isLeast_of {m N : ℕ} {Q : List ℕ} {χ : ℕ → Fin 3} (hq : ∀ x ∈ Q, x ∈ P N) (hn : Q.Nodup)
    (h : Need Q (m + 1)) (hv : Valid (P (N - 1)) χ) (hd : del (P (N - 1)) χ ≤ m) :
    IsLeast {n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col} N := by
  refine ⟨not_good_of_need hq hn h, fun k hk => ?_⟩
  by_contra hc
  exact hk _ ((good_of_valid hv hd).mono (by omega))

end Grt.Win
