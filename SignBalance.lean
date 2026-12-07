import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Loss of balance after removing mass from two signs

These finite inequalities concern nonnegative masses at a single input.
The hypotheses about the masses in a sieve application are separate.
-/

namespace ErdosStraus.SignBalance

/-- After removing total mass at most U, the original total K and an upper
bound D on the absolute imbalance give a lower bound on the smaller-to-larger
ratio. Both remaining masses may be zero in this cross-multiplied version. -/
theorem afterDeletion {a b x y K D U : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ a) (hyb : y ≤ b) (sum : a+b = K)
    (imbalance : |a-b| ≤ D) (removed : x+y ≤ U) :
    (K-D-2*U) * max (a-x) (b-y) ≤ (K+D) * min (a-x) (b-y) := by
  have diffs := abs_le.mp imbalance
  have lower : K-D-2*U ≤ 2 * min (a-x) (b-y) := by
    rcases le_total (a-x) (b-y) with h | h
    · rw [min_eq_left h]; linarith [diffs.1]
    · rw [min_eq_right h]; linarith [diffs.2]
  have upper : 2 * max (a-x) (b-y) ≤ K+D := by
    rcases le_total (a-x) (b-y) with h | h
    · rw [max_eq_right h]; linarith [diffs.1]
    · rw [max_eq_left h]; linarith [diffs.2]
  have lo : 0 ≤ min (a-x) (b-y) := le_min (sub_nonneg.mpr hxa) (sub_nonneg.mpr hyb)
  have hi : 0 ≤ max (a-x) (b-y) := le_trans lo min_le_max
  calc
    _ ≤ (2 * min (a-x) (b-y)) * max (a-x) (b-y) := mul_le_mul_of_nonneg_right lower hi
    _ = (2 * max (a-x) (b-y)) * min (a-x) (b-y) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right upper lo

/-- Strict numerical slack in a normalized comparison. The three bounds
are hypotheses at the given input. -/
theorem numericalMargin {K D U : ℝ} (total : 1/2 ≤ K)
    (imbalance : D ≤ 1/(11*3628800)) (removed : U ≤ 1/(8*9*8*7)) :
    (999/1000)*(K+D) < K-D-2*U := by linarith

end ErdosStraus.SignBalance
