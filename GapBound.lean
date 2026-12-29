import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Two inequalities for the spacing bound. The derivation of the normalized
fraction from a pair of solutions is a separate step.
-/

namespace ErdosStraus.GapBound

theorem window {p H : ℤ} (hp : 73 ≤ p) (hs : H^2 ≤ 2*p) : 6*H < p := by
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ 6*H-p by omega) (show 0 ≤ 6*H+p by omega)]

/-- Under the size and congruence conditions on m and n, every nonzero
offset gives a strict gap. No primality or coprimality hypothesis is needed here. -/
theorem bound {p H m n j : ℤ} (hh : 0 < H) (hp : 6*H < p)
    (hm : 0 < m) (hc : 8*m ≤ p+H) (hn : n = m+j*H) (hj : j ≠ 0) :
    16*m*n < (m-p*j)^2 := by
  have pos : 0 < p := by omega
  rcases lt_or_gt_of_ne hj with neg|plus
  · have lt : n < m := by
      have := mul_neg_of_neg_of_pos neg hh
      omega
    have small : p*j ≤ -p := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (show j+1 ≤ 0 by omega)]
    have f := mul_pos (show 0 < (m-p*j)-4*m by omega)
      (show 0 < (m-p*j)+4*m by omega)
    nlinarith [mul_pos hm (sub_pos.mpr lt)]
  · let D := 7*(p*j)-48*m
    have hD : 0 < D := by
      have r : p ≤ p*j := by
        nlinarith [mul_nonneg pos.le (show 0 ≤ j-1 by omega)]
      unfold D
      omega
    have t : 0 < p*j-6*(n-m) := by
      nlinarith [mul_pos (sub_pos.mpr hp) plus]
    have id : 147*((m-p*j)^2-16*m*n) =
        3*D^2+190*D*m+3*m^2+392*m*(p*j-6*(n-m)) := by
      unfold D
      ring
    have key : 0 < 147*((m-p*j)^2-16*m*n) := by
      rw [id]
      positivity
    linarith

end ErdosStraus.GapBound
