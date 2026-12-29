import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The exact gap formula

Use signed differences until the two index equations have been multiplied.
The square then accounts for both possible orders of the two solutions.
-/

namespace ErdosStraus.MixedGap

/-- Four times the product of the absolute denominator differences, divided by px. -/
def gap (p x y₁ z₁ y₂ z₂ : ℕ) : ℚ :=
  4 * |(y₁ : ℚ) - y₂| * |(z₂ : ℚ) - z₁| / (p * x)

/-- Keep the signs of the two differences to recover the order at equality. -/
theorem differences {p H x a b v w y₁ z₁ y₂ z₂ m n j : ℚ}
    (hx : 0 < x) (hh : 0 < H) (hb : 0 < b) (he : H+p = 4*x)
    (hy₁ : H*y₁ = p*x+a) (hz₁ : H*z₁ = p*x+v) (hv : a*v = (p*x)^2)
    (hy₂ : H*y₂ = p*x+p*b) (hz₂ : H*z₂ = p*x+w) (hw : b*w = p*x^2)
    (hr : a*n = 4*x*b*m) (hn : n = m+j*H) :
    n*(y₁-y₂) = b*(m-p*j) ∧ 4*b*m*(z₂-z₁) = p*x*(m-p*j) := by
  have key : 4*x*m - p*n = H*(m-p*j) := by
    linear_combination -m*he - p*hn
  constructor
  · apply mul_left_cancel₀ hh.ne'
    linear_combination n*hy₁ - n*hy₂ + hr + b*key
  · have hvw : 4*x*m*v = p*n*w := by
      apply mul_left_cancel₀ hb.ne'
      linear_combination -v*hr + n*hv - p*n*hw
    have eq : 4*x*m*(z₂-z₁) = (m-p*j)*w := by
      apply mul_left_cancel₀ hh.ne'
      linear_combination 4*x*m*hz₂ - 4*x*m*hz₁ - hvw + w*key
    apply mul_left_cancel₀ hx.ne'
    linear_combination b*eq + (m-p*j)*hw

/-- Equation (5), with the positive denominator mn cleared. -/
theorem normalized {p x b Y Z m n j : ℚ} (hp : 0 < p) (hx : 0 < x)
    (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (dy : n*Y = b*(m-p*j)) (dz : 4*b*m*Z = p*x*(m-p*j)) :
    4 * |Y| * |Z| / (p*x) * (m*n) = (m-p*j)^2 := by
  have prod : 4*Y*Z*(m*n) = p*x*(m-p*j)^2 := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination 4*b*m*Z*dy + b*(m-p*j)*dz
  have e := congrArg (fun u : ℚ => |u|) prod
  simp only [abs_mul, abs_of_pos hp, abs_of_pos hx, abs_of_pos hm, abs_of_pos hn,
    abs_of_pos (show (0 : ℚ) < 4 by positivity), abs_of_nonneg (sq_nonneg (m-p*j))] at e
  rw [div_mul_eq_mul_div, div_eq_iff (mul_pos hp hx).ne', mul_comm _ (p*x)]
  exact e

end ErdosStraus.MixedGap
