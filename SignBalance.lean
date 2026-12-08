import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

/-- Charging both deleted signs and their remaining imbalance together costs
at most the original imbalance plus twice the larger deletion. -/
theorem jointDeletion (a b x y : ℝ) :
    x + y + |(a - x) - (b - y)| ≤ |a - b| + 2 * max x y := by
  have left := le_abs_self (a - b)
  have right := neg_le_abs (a - b)
  have lower := le_max_left x y
  have upper := le_max_right x y
  rcases le_total 0 ((a - x) - (b - y)) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

/-- The sign with model mass `a` retains the smaller model mass. A sign
with zero model mass receives zero weight. -/
noncomputable def weight (a b : ℝ) : ℝ := min a b / a

theorem weightedModel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    weight a b * a = min a b := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a; simp [weight, hb]
  · simp [weight, ne_of_gt h]

/-- The balanced difference on the two retained signs. -/
noncomputable def test (A B a b : ℝ) : ℝ := weight a b * (A - a) + weight b a * (B - b)

/-- Genuine retained mass omitted by the balanced test. -/
noncomputable def recovered (A B a b : ℝ) : ℝ := (1 - weight a b) * A + (1 - weight b a) * B

theorem recovered_nonneg {A B a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ recovered A B a b := by
  have bounded {u v : ℝ} (hu : 0 ≤ u) : weight u v ≤ 1 := by
    rcases eq_or_lt_of_le hu with h | h
    · subst u; simp [weight]
    · exact (div_le_iff₀ h).mpr (by simp)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (bounded ha)) hA)
    (mul_nonneg (sub_nonneg.mpr (bounded hb)) hB)

/-- Exact recovery of the unsigned difference before any estimate. -/
theorem exactRecovery {a b : ℝ} (A B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    A + B - (a + b) = test A B a b + recovered A B a b - |a - b| := by
  have h₁ := weightedModel ha hb
  have h₂ := weightedModel hb ha
  unfold test recovered
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rw [min_eq_left h] at h₁
    rw [min_eq_right h] at h₂
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rw [min_eq_right h] at h₁
    rw [min_eq_left h] at h₂
    linarith

/-- Joined charge for each original record. The two positive recovery
terms survive unchanged: omitted retained mass and genuine deleted mass.
All masses have their original, unnormalized units. -/
theorem fullRecordBudget {a b x y : ℝ} (A B removed : ℝ)
    (hxa : x ≤ a) (hyb : y ≤ b) :
    test A B (a-x) (b-y) + recovered A B (a-x) (b-y) + removed
        - (|a-b| + 2 * max x y) ≤ A + B + removed - (a+b) := by
  linarith [exactRecovery A B (sub_nonneg.mpr hxa) (sub_nonneg.mpr hyb),
    jointDeletion a b x y]

/-- Summing the pointwise certificate keeps its common weights and charges. -/
theorem sumRecordBudget {ι : Type*} (s : Finset ι)
    (A B a b x y removed : ι → ℝ) (hx : ∀ i ∈ s, x i ≤ a i)
    (hy : ∀ i ∈ s, y i ≤ b i) :
    (∑ i ∈ s, (test (A i) (B i) (a i - x i) (b i - y i) +
      recovered (A i) (B i) (a i - x i) (b i - y i) + removed i -
      (|a i - b i| + 2 * max (x i) (y i)))) ≤
      ∑ i ∈ s, (A i + B i + removed i - (a i + b i)) :=
  Finset.sum_le_sum fun i hi => fullRecordBudget _ _ _ (hx i hi) (hy i hi)

end ErdosStraus.SignBalance
