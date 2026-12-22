import InfiniteBranch
import Mathlib.Data.Nat.Factorial.Basic

theorem factorial_window_composite {n d : ℕ} (low : 2 ≤ d) (high : d ≤ n) :
    ¬ Nat.Prime (n.factorial + d) := by
  intro prime
  have divides : d ∣ n.factorial + d :=
    dvd_add (Nat.dvd_factorial (by omega) high) (dvd_refl d)
  have pos := Nat.factorial_pos n
  rcases prime.eq_one_or_self_of_dvd d divides with one | self <;> omega

/-- Any increasing sequence of primes has arbitrarily large gaps after every
starting index. A factorial interval provides the obstruction to bounded gaps. -/
theorem large_gap_after {f : ℕ → ℕ} (prime : ∀ i, Nat.Prime (f i))
    (inc : ∀ i, f i < f (i+1)) (start threshold : ℕ) :
    ∃ i, start ≤ i ∧ threshold ≤ f (i+1) - f i := by
  let n := max (threshold+2) (f start+1)
  let cutoff := n.factorial+1
  have mono : StrictMono f := strictMono_nat_of_lt_succ inc
  have selfLE : ∀ i, i ≤ f i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have h := inc i; omega
  have before : f start ≤ cutoff := by
    have h := Nat.self_le_factorial n
    have le : f start+1 ≤ n := le_max_right _ _
    omega
  have crosses : ∃ i, cutoff < f i :=
    ⟨cutoff+1, by have h := selfLE (cutoff+1); omega⟩
  let first := Nat.find crosses
  have above : cutoff < f first := Nat.find_spec crosses
  have firstLater : start < first := by
    apply lt_of_not_ge
    intro bad
    exact (not_le_of_gt above) ((mono.monotone bad).trans before)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show first ≠ 0 by omega)
  have below : f i ≤ cutoff := by
    by_contra! h
    have smaller : i < first := by omega
    exact (Nat.find_min crosses smaller) h
  have outside : n.factorial+n < f first := by
    by_contra! h
    let d := f first - n.factorial
    have lo : 2 ≤ d := by dsimp [d, cutoff] at *; omega
    have hi : d ≤ n := by dsimp [d]; omega
    have eq : n.factorial+d = f first := by dsimp [d]; omega
    exact factorial_window_composite lo hi (eq ▸ prime first)
  have large : threshold+2 ≤ n := le_max_left _ _
  refine ⟨i, by omega, ?_⟩
  change first = i + 1 at hi
  rw [← hi]
  dsimp [cutoff] at below
  omega

/-- Bounded second differences spread each large gap over an arbitrarily
long consecutive interval of large gaps. -/
theorem long_runs_of_large_prime_gaps {b : ℕ} {f : ℕ → ℕ}
    (chain : InfinitePrimeChain b f) (start threshold runLength : ℕ) :
    ∃ i, start ≤ i ∧ ∀ j < runLength, threshold ≤ f (i+j+1)-f (i+j) := by
  obtain ⟨_, _, prime, inc, step⟩ := chain
  let gap (i : ℕ) := f (i+1)-f i
  have falls (i : ℕ) : gap i ≤ gap (i+1)+b := by
    have low := (step i).2
    have h := inc i
    have h' := inc (i+1)
    change f (i+1) < f (i+1+1) at h'
    change 2 * f (i+1) ≤ f (i+1+1) + f i + b at low
    dsimp [gap]
    omega
  obtain ⟨i, late, large⟩ := large_gap_after prime inc start (threshold+b*runLength)
  have propagate (j : ℕ) : gap i ≤ gap (i+j)+b*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have next := falls (i+j)
      change gap i ≤ gap (i+j+1) + b * (j+1)
      rw [Nat.mul_succ]
      omega
  refine ⟨i, late, fun j within => ?_⟩
  have contribution := Nat.mul_le_mul_left b (Nat.le_of_lt within)
  have bound := propagate j
  change threshold+b*runLength ≤ gap i at large
  change threshold ≤ gap (i+j)
  omega

example : ¬ Nat.Prime 8 ∧ ¬ Nat.Prime 9 := by
  constructor
  · exact factorial_window_composite (n := 3) (d := 2) (by decide) (by decide)
  · exact factorial_window_composite (n := 3) (d := 3) (by decide) (by decide)

#print axioms large_gap_after
#print axioms long_runs_of_large_prime_gaps
