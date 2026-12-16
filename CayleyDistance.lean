import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! # Reduced denominator and Cayley differences -/

namespace ErdosStraus.CayleyDistance

/-- A nonzero displacement leaves a reduced denominator strictly larger
than the invertible scale. -/
theorem reducedDenominator {n d r V : ℕ}
    (hn : 0 < n) (unit : n.Coprime d) (hr : 0 < r)
    (small : d * r < n) (rep : V + d * r = n) :
    n.gcd V = n.gcd r ∧ d < n / n.gcd V := by
  have eq : n.gcd V = n.gcd r := by
    rw [show V = n - d * r by omega, Nat.gcd_self_sub_right small.le,
      unit.symm.gcd_mul_left_cancel_right]
  refine ⟨eq, ?_⟩
  rw [eq, Nat.lt_div_iff_mul_lt_of_dvd (Nat.gcd_pos_of_pos_left r hn).ne'
    (Nat.gcd_dvd_left n r)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.gcd_le_right n hr)) small

/-- The cleared difference of two Cayley fractions is linear. -/
theorem cayleyDifference (d x y : ℤ) :
    (1 + d*x)*(1 - d*y) - (1 + d*y)*(1 - d*x) = 2*d*(x-y) := by
  ring

/-- For odd modulus and unit scale, the cleared Cayley difference
has the same gcd with the modulus as the difference of its inputs. -/
theorem cayleyGcd {n d : ℕ} (odd : Odd n) (unit : n.Coprime d) (x y : ℤ) :
    n.gcd ((1 + (d : ℤ)*x)*(1 - (d : ℤ)*y) -
      (1 + (d : ℤ)*y)*(1 - (d : ℤ)*x)).natAbs = n.gcd (x-y).natAbs := by
  have cop : Nat.Coprime (2*d) n :=
    (odd.coprime_two_right.mul_right unit).symm
  rw [cayleyDifference, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact cop.gcd_mul_left_cancel_right _

end ErdosStraus.CayleyDistance
