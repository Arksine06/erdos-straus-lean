import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Two divisors for a common first denominator, with their complementary factors.
-/

namespace ErdosStraus.PairedDivisors

variable {p x H w t : ℕ}

/-- The smaller witness needs only positivity, the factorization and divisibility. -/
theorem hit2 (hw : 0 < w) (ht : 0 < t) (hx : x = 4*w*t)
    (_he : H+p = 4*x) (hH : 0 < H) (hlt : H < p) (hd : H ∣ 4*w+1) :
    0 < p*t ∧ p*t < p*x ∧ p*t ∣ (p*x)^2 ∧ H ∣ p*x+p*t := by
  have hp : 0 < p := hH.trans hlt
  have htx : t < x := by
    rw [hx]
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < 4*w by omega) ht
  refine ⟨by positivity, Nat.mul_lt_mul_of_pos_left htx hp, ⟨4*p*x*w, ?_⟩, ?_⟩
  · rw [hx]
    ring
  · rw [show p*x+p*t = p*t*(4*w+1) by rw [hx]; ring]
    exact dvd_mul_of_dvd_right hd _

/-- Adding H*t keeps the congruence and gives the larger witness. -/
theorem hit1 (hw : 0 < w) (ht : 0 < t) (hx : x = 4*w*t)
    (he : H+p = 4*x) (hH : 0 < H) (hlt : H < p) (hd : H ∣ 4*w+1) :
    0 < 4*x*t ∧ 4*x*t < p*x ∧ 4*x*t ∣ (p*x)^2 ∧ H ∣ p*x+4*x*t := by
  have htx : 4*t ≤ x := by
    rw [hx]
    exact Nat.mul_le_mul_right t (show 4 ≤ 4*w by omega)
  have hxp : 0 < x := by omega
  refine ⟨by positivity, ?_, ⟨p^2*w, ?_⟩, ?_⟩
  · rw [show 4*x*t = 4*t*x by ring]
    exact Nat.mul_lt_mul_of_pos_right (show 4*t < p by omega) hxp
  · rw [hx]
    ring
  · rw [show p*x+4*x*t = (p*x+p*t)+H*t by rw [← he]; ring]
    exact dvd_add (hit2 hw ht hx he hH hlt hd).2.2.2 (dvd_mul_right H t)

theorem quotient1 (hw : 0 < w) (ht : 0 < t) (hx : x = 4*w*t)
    (he : H+p = 4*x) (hH : 0 < H) (hlt : H < p) (hd : H ∣ 4*w+1) :
    (p*x)^2 / (4*x*t) = p^2*w := by
  have hu := (hit1 hw ht hx he hH hlt hd).1
  rw [show (p*x)^2 = 4*x*t*(p^2*w) by rw [hx]; ring, Nat.mul_div_cancel_left _ hu]

theorem quotient2 (hw : 0 < w) (ht : 0 < t) (hx : x = 4*w*t)
    (he : H+p = 4*x) (hH : 0 < H) (hlt : H < p) (hd : H ∣ 4*w+1) :
    (p*x)^2 / (p*t) = 4*p*x*w := by
  have hu := (hit2 hw ht hx he hH hlt hd).1
  rw [show (p*x)^2 = p*t*(4*p*x*w) by rw [hx]; ring, Nat.mul_div_cancel_left _ hu]

end ErdosStraus.PairedDivisors
