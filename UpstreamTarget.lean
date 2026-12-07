import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import EasyOrdered
import StrictOrder

/-!
# The ordered rational target for problem 242

The predicate below is the conclusion of `Erdos242.erdos_242` in
`FormalConjectures/ErdosProblems/242.lean` at upstream commit
`28503fd490f4419ab2301b0503d9223ed764ef8a`.
The proofs use the definitions and local lemmas, independently of the
upstream declaration. The universal prime hypothesis remains open.
-/

namespace ErdosStraus.Upstream
open ErdosStraus.Universal

/-- Strictly increasing positive denominators and equality in the rationals. -/
def OrderedTarget (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- For positive inputs the integer check and the rational identity coincide. -/
theorem crossMultiplyIff {n x y z : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    4 * x * y * z = n * (x * y + x * z + y * z) ↔
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hy)
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hz)
  constructor
  · intro he
    have he' : (4 : ℚ) * x * y * z =
        (n : ℚ) * ((x : ℚ) * y + (x : ℚ) * z + (y : ℚ) * z) := by
      exact_mod_cast he
    field_simp [hn', hx', hy', hz']
    linear_combination he'
  · intro he
    field_simp [hn', hx', hy', hz'] at he
    have he' : (4 : ℚ) * x * y * z =
        (n : ℚ) * ((x : ℚ) * y + (x : ℚ) * z + (y : ℚ) * z) := by
      linear_combination he
    exact_mod_cast he'

/-- Strict natural witnesses and the upstream rational target give each other. -/
theorem strictIffOrderedTarget {n : ℕ} (hn : 0 < n) :
    (∃ x y z, x < y ∧ y < z ∧ Decomposition n x y z) ↔ OrderedTarget n := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hx, hy, hz, he⟩
    exact ⟨x, y, z, hx, hxy, hyz, (crossMultiplyIff hn hx hy hz).mp he⟩
  · rintro ⟨x, y, z, hx, hxy, hyz, he⟩
    have hy : 0 < y := by omega
    have hz : 0 < z := by omega
    exact ⟨x, y, z, hxy, hyz, hx, hy, hz, (crossMultiplyIff hn hx hy hz).mpr he⟩

/-- Positive witnesses at the primes one modulo four suffice for every n > 2. -/
theorem orderedTargetOfPrimeBranch
    (primeBranch : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ x y z, Decomposition p x y z)
    (n : ℕ) (hn : 2 < n) : OrderedTarget n := by
  apply (strictIffOrderedTarget (by omega : 0 < n)).mp
  by_cases even : n % 2 = 0
  · exact ErdosStraus.Easy.evenInput hn even
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact even (Nat.mod_eq_zero_of_dvd hd)
    have odd := hp.eq_two_or_odd.resolve_left hp2
    have atPrime : ∃ x y z, x < y ∧ y < z ∧ Decomposition p x y z := by
      by_cases r : p % 4 = 1
      · obtain ⟨x, y, z, h⟩ := primeBranch p hp r
        exact ErdosStraus.Order.strictOfPrimeDivisors r hp.eq_one_or_self_of_dvd h
      · apply ErdosStraus.Easy.threeModFourInput
        omega
    obtain ⟨x, y, z, hxy, hyz, h⟩ := atPrime
    obtain ⟨k, hk⟩ := hd
    have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ (by omega : 0 < n))
    rw [hk.trans (Nat.mul_comm p k)]
    exact ⟨_, _, _, ErdosStraus.Order.scaleStrict hkpos hxy hyz h⟩

/-- The prime reduction is an equivalence of universally quantified assertions. -/
theorem orderedTargetIffPrimeBranch :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
      (∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ x y z, Decomposition p x y z) := by
  constructor
  · intro h p hp r
    have hp2 := hp.two_le
    have hgt : 2 < p := by omega
    obtain ⟨x, y, z, _, _, he⟩ := (strictIffOrderedTarget hp.pos).mpr (h p hgt)
    exact ⟨x, y, z, he⟩
  · exact orderedTargetOfPrimeBranch

end ErdosStraus.Upstream
