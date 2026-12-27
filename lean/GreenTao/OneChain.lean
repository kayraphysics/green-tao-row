module

public import GreenTao.Chain

@[expose] public section

/-!
# One chain for both classes

Take `C` = (primes `6k+1`, descending) ++ `[3]` ++ (primes `6k+5`, ascending), with `3` at position `K`.
Windows left of `3` belong to class 1, windows right of it to class 5, and windows around `3` join the two.
All of them are windows of the same list, so one table `T` and `claims_of_steps` prove everything.
-/

namespace Grt.Win

/-- If the table contains the window of `a` primes before and `b` primes after position `K`, with at least `m + 1`
deletions, and these primes are among the first `N`, then the first `N` primes have no good colouring. -/
theorem isLeast_of_entry {C : List ℕ} {T : List Entry} {e : Entry} {m N : ℕ} {χ : ℕ → Fin 3}
    (h : ∀ i < T.length, Step C T i) (he : e ∈ T) (hw : m + 1 ≤ e.2.2.1)
    (hq : ∀ x ∈ win C e.1 e.2.1, x ∈ P N) (hn : (win C e.1 e.2.1).Nodup)
    (hv : Valid (P (N - 1)) χ) (hd : del (P (N - 1)) χ ≤ m) :
    IsLeast {n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col} N :=
  isLeast_of hq hn (fun χ hχ => hw.trans (claims_of_steps h e he χ hχ)) hv hd

end Grt.Win
