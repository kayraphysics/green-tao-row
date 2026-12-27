module

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Green-Tao numbers: the definition, and small computable checks

`Good n k col` says: `col` colours the first `n` primes (`Nat.nth Nat.Prime 0, …, n-1`) with `m` colours, and no
colour `c` contains an arithmetic progression with `k c` terms and difference `d > 0`.

`grt_m(k)` is the least `n` for which no good colouring exists.
-/

namespace Grt

open Nat

/-- `col` is a good colouring of the first `n` primes: no colour `c` contains a progression with `k c` terms. -/
def Good {m : ℕ} (n : ℕ) (k : Fin m → ℕ) (col : ℕ → Fin m) : Prop :=
  ∀ c : Fin m, ∀ a d : ℕ, 0 < d →
    ¬ ∀ j < k c, ∃ i < n, nth Nat.Prime i = a + j * d ∧ col i = c

/-- A good colouring for `n` is good for every `n' ≤ n`. -/
theorem Good.mono {m n n' : ℕ} {k : Fin m → ℕ} {col : ℕ → Fin m}
    (h : Good n k col) (hn : n' ≤ n) : Good n' k col := by
  intro c a d hd hall
  exact h c a d hd fun j hj => by
    obtain ⟨i, hi, h1, h2⟩ := hall j hj
    exact ⟨i, by omega, h1, h2⟩

/-! ## Membership by bit mask -/

/-- Bit mask of the numbers in a list. -/
def mask (l : List ℕ) : ℕ := l.foldl (fun m x => m ||| (1 <<< x)) 0

/-- Is `x` in the mask `m`? -/
def mem (m x : ℕ) : Bool := Nat.testBit m x

theorem testBit_foldl (l : List ℕ) (m x : ℕ) :
    Nat.testBit (l.foldl (fun m x => m ||| (1 <<< x)) m) x
      = (Nat.testBit m x || decide (x ∈ l)) := by
  induction l generalizing m with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : ¬ y = x := fun h => hxy h.symm
      simp [this, hxy]

theorem mem_mask_iff {l : List ℕ} {M x : ℕ} (h : mask l = M) : mem M x = true ↔ x ∈ l := by
  subst h; simp [mem, mask, testBit_foldl]

/-! ## Checking for progressions -/

/-- `S` has no 3-term progression: `2b - a ∉ S` for `a < b`. -/
def no3AP (S : List ℕ) (m : ℕ) : Bool :=
  S.all fun a => S.all fun b => !(decide (a < b) && mem m (2 * b - a))

theorem no3AP_sound {S : List ℕ} {M : ℕ} (hM : mask S = M) (h : no3AP S M = true)
    {a d : ℕ} (hd : 0 < d) (h0 : a ∈ S) (h1 : a + d ∈ S) (h2 : a + 2 * d ∈ S) : False := by
  simp only [no3AP, List.all_eq_true] at h
  have := h a h0 (a + d) h1
  have e : 2 * (a + d) - a = a + 2 * d := by omega
  rw [e, (mem_mask_iff hM).2 h2] at this
  simp at this; omega

/-! ## A fast primality test for n < 3025 = 55² -/

/-- Primality for `n < 3025`: no divisor between 2 and 54 that is smaller than `n`. -/
def primeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 55).all fun d => decide (d < 2) || decide (n ≤ d) || n % d != 0

theorem primeB_iff {n : ℕ} (hn : n < 3025) : primeB n = true ↔ Nat.Prime n := by
  constructor
  · intro h
    simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hp
    have hlt := (Nat.not_prime_iff_minFac_lt h2).1 hp
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hmin2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have h55 : n.minFac < 55 := by
      by_contra hc
      replace hc : 55 ≤ n.minFac := by omega
      have : 55 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hc 2
      omega
    have := hall n.minFac h55
    have hdvd := Nat.minFac_dvd n
    rcases this with (h | h) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd : d < 2
    · simp [hd]
    by_cases hnd : n ≤ d
    · simp [hnd]
    right
    intro hmod
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- A decision procedure for `Nat.Prime` that is fast in the kernel (`primeB` for `n < 3025`). -/
@[instance_reducible] def fastPrimeDec : DecidablePred Nat.Prime := fun n =>
  if hn : n < 3025 then decidable_of_iff (primeB n = true) (primeB_iff hn)
  else Nat.decidablePrime n

/-- `count` does not depend on the decision procedure. -/
theorem count_inst_irrel (n : ℕ) :
    @Nat.count Nat.Prime fastPrimeDec n = Nat.count Nat.Prime n := by
  congr

end Grt
