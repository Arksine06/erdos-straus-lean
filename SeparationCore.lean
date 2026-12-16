import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Excluding a smaller height in the separation family

The two short continued fraction cases lead to the same integer system.
This file handles the common obstruction after the reduction to that system.
The prime construction and the reduction itself are outside this theorem.
-/

namespace ErdosStraus.SeparationCore

/-- The size bounds contradict the divisibility forced by the two congruences. -/
theorem gap {H c x y u i j : ℤ}
    (hc : 0 < c) (hH : 3 * c + 1 < H) (hu : 0 < u)
    (hx : H - c ≤ x) (hy : H - 1 ≤ c * y)
    (prod : x * y = H * u + 1) (hi : x + 1 = u * i)
    (hj : y + 1 = u * j) (hd : H ∣ i + c * j) : False := by
  have hy' : 0 < y := by
    by_contra! hy0
    have := mul_nonpos_of_nonneg_of_nonpos hc.le hy0
    omega
  have hpos : 0 < i + c * j := by
    by_contra! h
    have h0 := mul_nonpos_of_nonneg_of_nonpos hu.le h
    have h1 := mul_pos hc (show 0 < y + 1 by omega)
    nlinarith only [hx, hc, hH, h0, h1, hi, congrArg (c * ·) hj]
  have low := Int.le_of_dvd hpos hd
  have low' := mul_le_mul_of_nonneg_left low hu.le
  have bad : (x - c) * (y - 1) - 2 * (c + 1) ≤ 0 := by
    nlinarith only [prod, hi, congrArg (c * ·) hj, low']
  have a : (H - 2 * c) * (H - 1 - c) ≤ (x - c) * (c * y - c) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have b := mul_pos (show 0 < H by omega) (show 0 < H - 3 * c - 1 by omega)
  have d := mul_nonpos_of_nonneg_of_nonpos hc.le bad
  nlinarith only [a, b, d]

/-- One obstruction for both a small integer witness and a small rational
representation. The equality involving a and b is a Bezout certificate. -/
theorem exclude {H c x y u a b : ℤ}
    (hc : 0 < c) (hH : 3 * c + 1 < H) (hu : 0 < u)
    (hx : 0 < x) (hy : 0 < y)
    (cop : a * H + b * u = 1) (prod : x * y = H * u + 1)
    (hmod : H ∣ x + c) (umod : u ∣ x + 1) : False := by
  have xbound := Int.le_of_dvd (show 0 < x + c by omega) hmod
  obtain ⟨k, hk⟩ := hmod
  obtain ⟨i, hi⟩ := umod
  have hcy : c * y + 1 = H * (k * y - u) := by
    linear_combination y * hk - prod
  have ybound := Int.le_of_dvd (show 0 < c * y + 1 from
    add_pos (mul_pos hc hy) (by decide)) (show H ∣ c * y + 1 from ⟨_, hcy⟩)
  let j := i * y - H
  have hj : y + 1 = u * j := by
    unfold j
    linear_combination y * hi - prod
  have mult : u * (i + c * j) = H * (k + k * y - u) := by
    linear_combination hk + hcy - hi - c * hj
  have div : H ∣ i + c * j := by
    refine ⟨a * (i + c * j) + b * (k + k * y - u), ?_⟩
    linear_combination b * mult - (i + c * j) * cop
  exact gap hc hH hu (by omega) (by omega) prod hi hj div

end ErdosStraus.SeparationCore
