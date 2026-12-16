import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integer identities for affine lines of three-term unit fractions

Everything is over the integers so that the line directions may be signed.
The line numerator is kept undivided throughout. The results concern the
congruences, the divisor test and the exceptional zero numerator. They do
not assert that any line contains a solution or give an asymptotic count.
-/

namespace ErdosStraus.AffineLines

variable {m a b c d p H T u v α β γ D E W S h t i j L : ℤ}

/-- Two products on the same quadratic congruence give a linear
constraint on the difference of their coordinates. -/
theorem difference {q z z' : ℤ} (ma : m*a ≠ 0)
    (base : H*T = q + m*a^2*z)
    (shifted : (H+m*a*u)*(T+m*a*v) = q + m*a^2*z') :
    a ∣ T*u + H*v := by
  refine ⟨z' - z - m*u*v, ?_⟩
  apply mul_left_cancel₀ ma
  linear_combination shifted - base

/-- The affine constraint on the coordinates relative to a chosen origin. -/
theorem offset {q z : ℤ} (ma : m*a ≠ 0)
    (origin : h*t = q + m*a*L)
    (point : (h+m*a*i)*(t+m*a*j) = q + m*a^2*z) :
    a ∣ t*i + h*j + L := by
  refine ⟨z - m*i*j, ?_⟩
  apply mul_left_cancel₀ ma
  linear_combination point - origin

/-- The line parameter lies in a single class modulo m times a squared. -/
theorem lineSpacing {j₀ : ℤ} (cop : IsCoprime a h)
    (affine : a ∣ t*i + h*j + L) (origin : a ∣ h*j₀ + L)
    (dir : a ∣ t*u + h*v) :
    m*a^2 ∣ u*(t+m*a*j) - v*(h+m*a*i) - (u*t-v*h+m*a*u*j₀) := by
  have det : a ∣ u*(j-j₀) - v*i := by
    apply cop.dvd_of_dvd_mul_left
    rw [show h*(u*(j-j₀) - v*i) =
      u*((t*i + h*j + L) - (h*j₀ + L)) - i*(t*u + h*v) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub affine origin) _)
      (dvd_mul_of_dvd_right dir _)
  obtain ⟨k, hk⟩ := det
  refine ⟨k, ?_⟩
  linear_combination m*a*hk

/-- A line is indexed by its signed determinant. -/
theorem constantOnLine (k : ℤ) :
    u*(T+k*v) - v*(H+k*u) = u*T-v*H := by ring

/-- The numerator before division by m times a squared. -/
def numerator (α γ D E u v W : ℤ) : ℤ :=
  E*D*W + u*E*γ - v*D*α

/-- The product equation after clearing the two auxiliary factors. -/
theorem product (eq : m*c*a*b*d = α*d + β*a + γ*b)
    (left : E*H+α = m*a*c*b) (right : D*T+γ = m*a*c*d) :
    E*D*(H*T) = m*β*c*a^2 + α*γ := by
  linear_combination (D*T+γ)*left + (m*a*c*b)*right + m*c*a*eq -
    γ*left - α*right

/-- Rewrite the direction congruence without modular inverses. -/
theorem scaledDirection (left : E*H+α = m*a*c*b)
    (right : D*T+γ = m*a*c*d) (dir : a ∣ T*u + H*v) :
    a ∣ u*E*γ + v*D*α := by
  obtain ⟨k, hk⟩ := dir
  refine ⟨m*c*(u*E*d+v*D*b)-E*D*k, ?_⟩
  linear_combination v*D*left + u*E*right - E*D*hk

/-- Cancelling the invertible coefficient is what supplies a second
factor of a in the line numerator. -/
theorem determinant (cop : IsCoprime a α) (rel : a ∣ α*d + γ*b)
    (dir : a ∣ u*E*γ + v*D*α) :
    a ∣ u*E*d - v*D*b := by
  apply cop.dvd_of_dvd_mul_left
  rw [show α*(u*E*d - v*D*b) =
    u*E*(α*d + γ*b) - b*(u*E*γ + v*D*α) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right rel _) (dvd_mul_of_dvd_right dir _)

/-- Exact factorization, including its sign. -/
theorem factor (left : E*H+α = m*a*c*b) (right : D*T+γ = m*a*c*d)
    (line : u*T-v*H = W) :
    numerator α γ D E u v W = m*a*c*(u*E*d - v*D*b) := by
  unfold numerator
  linear_combination u*E*right - v*D*left - E*D*line

/-- Divisor test on a genuine point. -/
theorem lineDivisor (cop : IsCoprime a α) (eq : m*c*a*b*d = α*d + β*a + γ*b)
    (left : E*H+α = m*a*c*b) (right : D*T+γ = m*a*c*d)
    (dir : a ∣ T*u + H*v) (line : u*T-v*H = W) :
    m*a^2*c ∣ numerator α γ D E u v W := by
  have rel : a ∣ α*d + γ*b := by
    refine ⟨m*c*b*d - β, ?_⟩
    linear_combination -eq
  obtain ⟨k, hk⟩ := determinant cop rel (scaledDirection left right dir)
  rw [factor left right line, hk]
  exact ⟨k, by ring⟩

/-- This divisibility needs no actual solution on the line. The variables
b and d here are the unscaled coordinates of an auxiliary lattice point. -/
theorem integralOnLine (ma : m*a ≠ 0) (cop : IsCoprime a α)
    (left : E*H+α = m*a*b) (right : D*T+γ = m*a*d)
    (prod : m*a^2 ∣ E*D*(H*T) - α*γ)
    (dir : a ∣ T*u + H*v) (line : u*T-v*H = W) :
    m*a^2 ∣ numerator α γ D E u v W := by
  obtain ⟨z, hz⟩ := prod
  have rel : a ∣ α*d + γ*b := by
    refine ⟨m*b*d - z, ?_⟩
    apply mul_left_cancel₀ ma
    linear_combination (D*T)*left + (m*a*b)*right - α*right - hz
  have l : E*H+α = m*a*1*b := by simpa using left
  have r : D*T+γ = m*a*1*d := by simpa using right
  obtain ⟨k, hk⟩ := determinant cop rel (scaledDirection l r dir)
  rw [factor l r line, hk]
  exact ⟨k, by ring⟩

/-- When the numerator vanishes, its slope fixes the reduced ratio. -/
theorem zeroSlope (mac : m*a*c ≠ 0)
    (left : E*H+α = m*a*c*b) (right : D*T+γ = m*a*c*d)
    (line : u*T-v*H = W) (zero : numerator α γ D E u v W = 0) :
    u*E*d = v*D*b := by
  rw [factor left right line] at zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left mac)

/-- Two positive primitive pairs with the same nonzero slope are identical.
The nonzero coefficient may have either sign. -/
theorem primitiveUnique {b' d' U V : ℤ} (nz : U ≠ 0)
    (pb : 0 < b) (pb' : 0 < b') (red : IsCoprime b d) (red' : IsCoprime b' d')
    (slope : U*d = V*b) (slope' : U*d' = V*b') :
    b = b' ∧ d = d' := by
  have cross : d*b' = d'*b := by
    apply mul_left_cancel₀ nz
    linear_combination b'*slope - b*slope'
  have same : b = b' := by
    apply Int.dvd_antisymm pb.le pb'.le
    · apply red.dvd_of_dvd_mul_left
      rw [cross]
      exact dvd_mul_left _ _
    · apply red'.dvd_of_dvd_mul_left
      rw [← cross]
      exact dvd_mul_left _ _
  exact ⟨same, mul_left_cancel₀ nz (by rw [slope, slope', same])⟩

/-- For a fixed nonzero product the first coordinate satisfies a quadratic. -/
theorem intersection (line : u*T-v*H = W) (prod : H*T = S) :
    v*H^2 + W*H - u*S = 0 := by
  linear_combination -H*line + u*prod

/-- A nonzero quadratic coefficient leaves at most two first coordinates. -/
theorem atMostTwo {x y z : ℤ} (nv : v ≠ 0) (xy : x ≠ y)
    (hx : v*x^2 + W*x - u*S = 0) (hy : v*y^2 + W*y - u*S = 0)
    (hz : v*z^2 + W*z - u*S = 0) :
    z = x ∨ z = y := by
  by_contra! bad
  have prod : v*(x-y)*(z-x)*(z-y) = 0 := by
    linear_combination (y-z)*hx + (z-x)*hy + (x-y)*hz
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero nv (sub_ne_zero.mpr xy))
    (sub_ne_zero.mpr bad.1)) (sub_ne_zero.mpr bad.2) prod

/-- The remaining axis direction fixes T, hence H when T is nonzero. -/
theorem horizontalUnique {H' T' : ℤ} (nu : u ≠ 0) (nt : T ≠ 0)
    (l : u*T = W) (l' : u*T' = W) (prod : H*T = S) (prod' : H'*T' = S) :
    H = H' ∧ T = T' := by
  have same : T = T' := mul_left_cancel₀ nu (l.trans l'.symm)
  exact ⟨mul_right_cancel₀ nt (by rw [prod, same, prod']), same⟩

/-- The slope fixes the remaining factor once the primitive pair is known. -/
theorem coefficientUnique {c' : ℤ} (nz : m*a*b*d ≠ 0)
    (eq : m*c*a*b*d = α*d + β*a + γ*b)
    (eq' : m*c'*a*b*d = α*d + β*a + γ*b) : c = c' := by
  apply mul_left_cancel₀ nz
  linear_combination eq - eq'

/-- One step in the progression of admissible line indices. -/
theorem numeratorStep (k : ℤ) :
    numerator α γ D E u v (W + m*a^2*k) =
      numerator α γ D E u v W + m*a^2*(E*D*k) := by
  unfold numerator
  ring

section FirstPattern

/-- Difference directions for the first pattern at 4/p. -/
theorem firstDirection {c' : ℤ} (ha : a ≠ 0)
    (left : H+p = 4*c*a*b) (right : p*T+1 = 4*c*a*d)
    (prod : H*T = 4*c*a^2+1)
    (other : (H+4*a*u)*(T+4*a*v) = 4*c'*a^2+1) :
    a ∣ u + p^2*v := by
  have dir : a ∣ T*u + H*v := by
    apply difference (m := 4) (q := 1) (z := c) (z' := c')
    · exact mul_ne_zero (by decide) ha
    · linear_combination prod
    · linear_combination other
  obtain ⟨k,hk⟩ := dir
  exact ⟨4*c*(d*u+p*b*v)-p*k, by
    linear_combination p*v*left + u*right - p*hk⟩

/-- Recover both linear relations from the three product identities. -/
theorem firstRelations (ca : 4*c*a ≠ 0)
    (left : H+p = 4*c*a*b) (right : p*T+1 = 4*c*a*d)
    (prod : H*T = 4*c*a^2+1) : b*T = a+d ∧ H*d = p*a+b := by
  have tr : b*T = a+d := by
    apply mul_left_cancel₀ ca
    linear_combination prod + right - T*left
  exact ⟨tr, by linear_combination b*prod - H*tr - a*left⟩

/-- On the line u*T-v*H = W the prime-pattern numerator depends only on W. -/
theorem firstConstant (line : u*T-v*H = W) :
    u*(p*T+1)-v*p*(p+H) = p*W+u-v*p^2 := by
  linear_combination p*line

/-- A direction satisfying the lattice congruence supplies the full
factor 4*a^2*c without a separate coprimality hypothesis. -/
theorem firstDivisor (ca : 4*c*a ≠ 0)
    (left : H+p = 4*c*a*b) (right : p*T+1 = 4*c*a*d)
    (prod : H*T = 4*c*a^2+1) (dir : a ∣ u+p^2*v) :
    4*a^2*c ∣ u*(p*T+1)-v*p*(p+H) := by
  have hd := (firstRelations ca left right prod).2
  have rel : p*d+b = a*(4*c*b*d-p) := by
    linear_combination d*left - hd
  obtain ⟨L,hL⟩ := dir
  have det : u*d-v*p*b = a*(d*L-v*p*(4*c*b*d-p)) := by
    linear_combination d*hL - v*p*rel
  refine ⟨d*L-v*p*(4*c*b*d-p), ?_⟩
  linear_combination u*right - v*p*left + 4*c*a*det

/-- The exceptional slope in the first pattern. -/
theorem firstZeroSlope (ca : 4*c*a ≠ 0)
    (left : H+p = 4*c*a*b) (right : p*T+1 = 4*c*a*d)
    (zero : u*(p*T+1)-v*p*(p+H) = 0) : u*d = v*p*b := by
  apply mul_left_cancel₀ ca
  linear_combination zero - u*right + v*p*left

/-- In the short direction range the numerator cannot vanish.
This argument only needs p positive and does not use primality. -/
theorem firstNonzero (hp : 0 < p) (sum : 0 < p+H)
    (lo : -p < u) (hi : u < p) (dir : u ≠ 0 ∨ v ≠ 0) :
    u*(p*T+1)-v*p*(p+H) ≠ 0 := by
  intro zero
  have du : p ∣ u := ⟨v*(p+H)-u*T, by linear_combination zero⟩
  have zu : u = 0 := by
    rcases lt_trichotomy u 0 with neg | eq | pos
    · have := Int.le_of_dvd (neg_pos.mpr neg) (dvd_neg.mpr du)
      omega
    · exact eq
    · exact (hi.not_ge (Int.le_of_dvd pos du)).elim
  rw [zu] at zero
  have vanish : v*(p*(p+H)) = 0 := by linear_combination -zero
  exact mul_ne_zero (dir.resolve_left (not_not.mpr zu))
    (mul_ne_zero hp.ne' sum.ne') vanish

end FirstPattern

end ErdosStraus.AffineLines
