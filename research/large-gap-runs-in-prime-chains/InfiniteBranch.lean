import Target
import Mathlib

/- A pair is live when it occurs with arbitrarily long continuations in admissible lists. -/
def PrimeChainLive (b p q : ℕ) : Prop :=
  ∀ n : ℕ, ∃ (xs : List ℕ) (i : ℕ), chain181437 b xs ∧
    xs.getD i 0 = p ∧ xs.getD (i+1) 0 = q ∧ i+2+n ≤ xs.length

private lemma primeAt {b : ℕ} {xs : List ℕ} (valid : chain181437 b xs)
    {i : ℕ} (within : i < xs.length) : Nat.Prime (xs.getD i 0) := by
  rw [List.getD_eq_getElem _ _ within]
  exact valid.2.1 _ (List.getElem_mem within)

private lemma live_successor {b p q : ℕ} (live : PrimeChainLive b p q) :
    ∃ r, PrimeChainLive b q r ∧ Nat.Prime r ∧ q < r ∧
      r + p ≤ 2*q + b ∧ 2*q ≤ r + p + b := by
  classical
  by_contra! noNext
  let admissible (r : ℕ) : Prop :=
    Nat.Prime r ∧ q < r ∧ r + p ≤ 2*q + b ∧ 2*q ≤ r + p + b
  have blocked (r : ℕ) (hr : admissible r) :
      ∃ n : ℕ, ¬ ∃ (xs : List ℕ) (i : ℕ), chain181437 b xs ∧
        xs.getD i 0 = q ∧ xs.getD (i+1) 0 = r ∧ i+2+n ≤ xs.length := by
    by_contra! unblocked
    exact (not_lt_of_ge hr.2.2.2) (noNext r unblocked hr.1 hr.2.1 hr.2.2.1)
  let cutoff (r : ℕ) : ℕ := if hr : admissible r then (blocked r hr).choose else 0
  let bound := (Finset.range (2*q+b+1)).sup cutoff
  obtain ⟨xs, i, valid, atP, atQ, length⟩ := live (bound+1)
  let r := xs.getD (i+2) 0
  have within : i + 2 < xs.length := by omega
  have hr : admissible r := by
    obtain ⟨upper, lower⟩ := valid.2.2.2 i within
    have inc := valid.2.2.1 (i+1) (by omega)
    change xs.getD (i+1) 0 < r at inc
    rw [atQ] at inc
    rw [atP, atQ] at upper lower
    exact ⟨primeAt valid within, inc, upper, lower⟩
  have inRange : r ∈ Finset.range (2*q+b+1) := by
    have upper := hr.2.2.1
    simp only [Finset.mem_range]
    omega
  have leBound : cutoff r ≤ bound := Finset.le_sup (f := cutoff) inRange
  have hcut : cutoff r = (blocked r hr).choose := dite_eq_left hr
  rw [hcut] at leBound
  exact (blocked r hr).choose_spec ⟨xs, i+1, valid, atQ, rfl, by omega⟩

def InfinitePrimeChain (b : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 2 ∧ f 1 = 3 ∧
  (∀ i, Nat.Prime (f i)) ∧
  (∀ i, f i < f (i+1)) ∧
  ∀ i, f (i+2) + f i ≤ 2 * f (i+1) + b ∧
       2 * f (i+1) ≤ f (i+2) + f i + b

theorem infinitePrimeChain_of_unbounded {b : ℕ}
    (long : ∀ n : ℕ, ∃ xs, chain181437 b xs ∧ n ≤ xs.length) :
    ∃ f, InfinitePrimeChain b f := by
  have start : PrimeChainLive b 2 3 := by
    intro n
    obtain ⟨xs, valid, length⟩ := long (2+n)
    obtain ⟨tail, rfl⟩ := valid.1
    exact ⟨2 :: 3 :: tail, 0, valid, rfl, rfl, length⟩
  let State := { pair : ℕ × ℕ // PrimeChainLive b pair.1 pair.2 }
  let step (s : State) : State :=
    ⟨(s.val.2, (live_successor s.property).choose), (live_successor s.property).choose_spec.1⟩
  let states : ℕ → State := Nat.rec ⟨(2, 3), start⟩ fun _ previous => step previous
  let f (i : ℕ) : ℕ := (states i).val.1
  have next (i : ℕ) : f (i+1) = (states i).val.2 := rfl
  have checks (i : ℕ) : Nat.Prime (f (i+2)) ∧ f (i+1) < f (i+2) ∧
      f (i+2) + f i ≤ 2 * f (i+1) + b ∧
      2 * f (i+1) ≤ f (i+2) + f i + b := by
    rw [next i, next (i+1)]
    exact (live_successor (states i).property).choose_spec.2
  refine ⟨f, rfl, rfl, ?_, ?_, fun i => (checks i).2.2⟩
  · intro i
    cases i with
    | zero => exact (by decide : Nat.Prime 2)
    | succ i =>
      cases i with
      | zero => exact (by decide : Nat.Prime 3)
      | succ i => exact (checks i).1
  · intro i
    cases i with
    | zero => exact (by decide : 2 < 3)
    | succ i => exact (checks i).2.1

private lemma infinitePrimeChain_prefix {b : ℕ} {f : ℕ → ℕ}
    (h : InfinitePrimeChain b f) (n : ℕ) :
    chain181437 b (List.ofFn fun i : Fin (n+2) => f i) := by
  rcases h with ⟨zero, one, prime, inc, step⟩
  let xs := List.ofFn fun i : Fin (n+2) => f i
  have length : xs.length = n+2 := List.length_ofFn
  have value (i : ℕ) (hi : i < xs.length) : xs.getD i 0 = f i := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_ofFn _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨List.ofFn (fun i : Fin n => f (i+2)), by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, zero, one]⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact prime i.val
  · intro i hi
    change i+1 < xs.length at hi
    change xs.getD i 0 < xs.getD (i+1) 0
    rw [value i (by omega), value (i+1) hi]
    exact inc i
  · intro i hi
    change i+2 < xs.length at hi
    change xs.getD (i+2) 0 + xs.getD i 0 ≤ 2 * xs.getD (i+1) 0 + b ∧
      2 * xs.getD (i+1) 0 ≤ xs.getD (i+2) 0 + xs.getD i 0 + b
    rw [value i (by omega), value (i+1) (by omega), value (i+2) hi]
    exact step i

theorem primeChain_bounded_iff_no_infinite (b : ℕ) :
    (∃ L : ℕ, ∀ xs, chain181437 b xs → xs.length ≤ L) ↔ ¬ ∃ f, InfinitePrimeChain b f := by
  constructor
  · rintro ⟨L, bound⟩ ⟨f, chain⟩
    have le := bound _ (infinitePrimeChain_prefix chain L)
    rw [List.length_ofFn] at le
    omega
  · intro noInfinite
    by_contra! unbounded
    apply noInfinite
    exact infinitePrimeChain_of_unbounded fun n => by
      obtain ⟨xs, chain, length⟩ := unbounded n
      exact ⟨xs, chain, by omega⟩

#print axioms primeChain_bounded_iff_no_infinite

/-- Every infinite branch forces a square-root upper bound on the distance to the next prime. -/
theorem nextPrime_bound_of_infinitePrimeChain {b : ℕ} {f : ℕ → ℕ}
    (chain : InfinitePrimeChain b f) (x : ℕ) (hx : 2 ≤ x) :
    ∃ p, Nat.Prime p ∧ x < p ∧ (p-x)^2 ≤ 1 + (2*b+b^2)*x := by
  obtain ⟨first, second, prime, inc, step⟩ := chain
  let gap (i : ℕ) := f (i+1) - f i
  let factor := 2*b+b^2
  have gapPlus (i : ℕ) : f i + gap i = f (i+1) := by
    dsimp [gap]
    have hi := inc i
    omega
  have positive (i : ℕ) : 1 ≤ gap i := by
    dsimp [gap]
    have hi := inc i
    omega
  have growth (i : ℕ) : gap (i+1) ≤ gap i + b := by
    have upper := (step i).1
    have h := gapPlus i
    have h' := gapPlus (i+1)
    change f (i+1) + gap (i+1) = f (i+2) at h'
    omega
  have gapBound (i : ℕ) : (gap i)^2 ≤ 1 + factor * f i := by
    induction i with
    | zero =>
      have gapZero : gap 0 = 1 := by simp [gap, first, second]
      simp [gapZero]
    | succ i ih =>
      calc
        gap (i+1)^2 ≤ (gap i + b)^2 := Nat.pow_le_pow_left (growth i) 2
        _ = gap i^2 + (2*b)*gap i + b^2 := by ring
        _ ≤ gap i^2 + (2*b)*gap i + b^2*gap i :=
          Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (b^2) (positive i)) _
        _ = gap i^2 + factor*gap i := by dsimp [factor]; ring
        _ ≤ 1 + factor * f i + factor*gap i := Nat.add_le_add_right ih _
        _ = 1 + factor * f (i+1) := by rw [← gapPlus i, Nat.mul_add, Nat.add_assoc]
  have unbounded (i : ℕ) : i < f i := by
    induction i with
    | zero => simp [first]
    | succ i ih =>
      have hi := inc i
      omega
  have existsAbove : ∃ i, x < f i := ⟨x, unbounded x⟩
  let i := Nat.find existsAbove
  have above : x < f i := Nat.find_spec existsAbove
  have iPositive : 0 < i := by
    by_contra! h
    have h0 : i = 0 := by omega
    rw [h0, first] at above
    omega
  obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have before : f j ≤ x := by
    apply Nat.le_of_not_gt
    apply Nat.find_min existsAbove
    change j < i
    omega
  refine ⟨f i, prime i, above, ?_⟩
  rw [eq]
  calc
    (f (j+1)-x)^2 ≤ (gap j)^2 :=
      Nat.pow_le_pow_left (Nat.sub_le_sub_left before _) 2
    _ ≤ 1 + factor*f j := gapBound j
    _ ≤ 1 + factor*x := Nat.add_le_add_left (Nat.mul_le_mul_left _ before) _

#print axioms nextPrime_bound_of_infinitePrimeChain
