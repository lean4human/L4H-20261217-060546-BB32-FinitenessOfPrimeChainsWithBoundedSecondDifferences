-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib

open Function

namespace PrimeChainPeriodicBlocks

def blockStep {R : Type*} [CommRing R] (len offset drift : R) (s : R × R) :
    R × R :=
  (s.1 + len * s.2 + offset, s.2 + drift)

theorem blockStep_iterate {R : Type*} [CommRing R] (len offset drift : R)
    (s : R × R) (n : ℕ) :
    (blockStep len offset drift)^[n] s =
      (s.1 + (n : R) * (len * s.2 + offset) + (n.choose 2 : R) * len * drift,
        s.2 + (n : R) * drift) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    have binom : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    simp only [blockStep, binom, Nat.cast_add, Nat.cast_one]
    apply Prod.ext <;> simp <;> ring

/-- A finite sequence of equal acceleration blocks has the same affine
update at each boundary. No recurrence beyond the final block is used. -/
theorem boundaries_iterate {R : Type*} [CommRing R] (state : ℕ → R × R)
    (accel : ℕ → R) (period blocks : ℕ)
    (update : ∀ i < blocks * period,
      state (i+1) = ((state i).1 + (state i).2, (state i).2 + accel i))
    (repeated : ∀ j < blocks, ∀ i < period, accel (j*period+i) = accel i) :
    ∃ offset drift : R, ∀ j ≤ blocks,
      state (j*period) = (blockStep (period : R) offset drift)^[j] (state 0) := by
  have withinBlock : ∀ n ≤ period, ∃ offset drift : R, ∀ j < blocks,
      state (j*period+n) = blockStep (n : R) offset drift (state (j*period)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, 0, ?_⟩
      intro j _
      simp [blockStep]
    | succ n ih =>
      intro hn
      have prior : n < period := by omega
      obtain ⟨offset, drift, equals⟩ := ih prior.le
      refine ⟨offset+drift, drift+accel n, ?_⟩
      intro j within
      have inRange : j*period+n < blocks*period := calc
        j*period+n < j*period+period := Nat.add_lt_add_left prior _
        _ = (j+1)*period := by rw [Nat.add_mul, one_mul]
        _ ≤ blocks*period := Nat.mul_le_mul_right _ (by omega)
      rw [← Nat.add_assoc, update _ inRange,
        repeated j within n prior, equals j within]
      simp only [blockStep, Nat.cast_add, Nat.cast_one]
      apply Prod.ext <;> simp <;> ring
  obtain ⟨offset, drift, block⟩ := withinBlock period le_rfl
  refine ⟨offset, drift, ?_⟩
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have prior : j < blocks := by omega
    rw [iterate_succ_apply', Nat.add_mul, one_mul, block j prior,
      ih prior.le]

/-- At an odd starting prime q, q full blocks of the same second differences
modulo q force divisibility by q at the next block boundary. -/
theorem divisible_at_periodic_boundary (values : ℕ → ℕ) (q period : ℕ)
    (prime : Nat.Prime q) (oddPrime : 2 < q) (start : values 0 = q)
    (repeated : ∀ j < q, ∀ i < period,
      let a : ℕ → ZMod q := fun n =>
        (values (n+2) : ZMod q) - 2 * (values (n+1) : ZMod q) + (values n : ZMod q)
      a (j*period+i) = a i) :
    q ∣ values (q*period) := by
  let state : ℕ → ZMod q × ZMod q := fun n =>
    ((values n : ZMod q), (values (n+1) : ZMod q) - (values n : ZMod q))
  let accel : ℕ → ZMod q := fun n =>
    (values (n+2) : ZMod q) - 2 * (values (n+1) : ZMod q) + (values n : ZMod q)
  have update : ∀ i < q*period,
      state (i+1) = ((state i).1 + (state i).2, (state i).2 + accel i) := by
    intro i _
    apply Prod.ext <;> dsimp [state, accel]
    · ring
    · rw [Nat.add_assoc]
      ring
  obtain ⟨offset, drift, boundaries⟩ :=
    boundaries_iterate state accel period q update repeated
  have step := boundaries q le_rfl
  rw [blockStep_iterate] at step
  have binomZero : (q.choose 2 : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (prime.dvd_choose_self (by decide) oddPrime)
  rw [ZMod.natCast_self, binomZero] at step
  have first := congrArg Prod.fst step
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [state, start, ZMod.natCast_self] using first

/-- If the boundary value is strictly larger than the initial prime,
it cannot also be prime. -/
theorem not_prime_at_periodic_boundary (values : ℕ → ℕ) (q period : ℕ)
    (prime : Nat.Prime q) (oddPrime : 2 < q) (start : values 0 = q)
    (larger : q < values (q*period))
    (repeated : ∀ j < q, ∀ i < period,
      let a : ℕ → ZMod q := fun n =>
        (values (n+2) : ZMod q) - 2 * (values (n+1) : ZMod q) + (values n : ZMod q)
      a (j*period+i) = a i) :
    ¬ Nat.Prime (values (q*period)) := by
  intro endpointPrime
  obtain one | endpoint := (Nat.dvd_prime endpointPrime).mp
    (divisible_at_periodic_boundary values q period prime oddPrime start repeated)
  · exact prime.ne_one one
  · exact (Nat.ne_of_lt larger) endpoint

end PrimeChainPeriodicBlocks

#print axioms PrimeChainPeriodicBlocks.not_prime_at_periodic_boundary
