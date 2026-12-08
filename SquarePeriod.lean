import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import UniversalGlue

/-! # Square divisibility in the period construction

The two period equations fix the first two denominators. The third has
numerator `3*p*a*b` and denominator `n`. Moving along the period replaces
its integrality test by a divisibility test on `a^2`.
-/

namespace ErdosStraus.SquarePeriod

open ErdosStraus.Universal

/-- The exact divisibility test retains the factors that may share primes
with the period. It applies even when the period is not squarefree. -/
theorem productDvdIff {p n a b q : ℕ} (period : b + 8*n = q*a) :
    n ∣ 3*p*a*b ↔ n ∣ (3*p*q)*a^2 := by
  calc
    n ∣ 3*p*a*b ↔ n ∣ 3*p*a*b + n*(24*p*a) :=
      Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)
    _ ↔ n ∣ (3*p*q)*a^2 := by
      rw [show 3*p*a*b + n*(24*p*a) = (3*p*a)*(b + 8*n) by ring, period]
      ring_nf

/-- If the coefficient is a unit modulo the period, square divisibility
is also necessary for the third denominator to be an integer. -/
theorem squareDvdIff {p n a b q : ℕ} (period : b + 8*n = q*a)
    (unit : n.Coprime (3*p*q)) : n ∣ 3*p*a*b ↔ n ∣ a^2 := by
  rw [productDvdIff period]
  exact ⟨unit.dvd_of_dvd_mul_left, fun h => h.trans (Nat.dvd_mul_left _ _)⟩

/-- With the first two denominators fixed, the decomposition equation
determines the exact value of the third denominator. -/
theorem decompositionIff {p n a b q z : ℕ} (hp : 0 < p)
    (period : b + 8*n = q*a) (step : 96*b = p+q) :
    Decomposition p (24*b) (24*p*a) z ↔ n*z = 3*p*a*b := by
  have hb : 0 < b := by omega
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at period; omega)
  have lattice : (96*b)*a = p*a + b + 8*n := by
    rw [step, add_mul, ← period]
    ring
  have lhs : 4*(24*b)*(24*p*a)*z = (24*p*z)*(p*a+b) + (192*p)*(n*z) := by
    calc
      _ = (24*p*z)*((96*b)*a) := by ring
      _ = _ := by rw [lattice]; ring
  have rhs : p*((24*b)*(24*p*a) + (24*b)*z + (24*p*a)*z) =
      (24*p*z)*(p*a+b) + (192*p)*(3*p*a*b) := by ring
  constructor
  · rintro ⟨_, _, _, eqn⟩
    rw [lhs, rhs] at eqn
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 192*p) (Nat.add_left_cancel eqn)
  · intro integral
    have hz : 0 < z := Nat.pos_of_mul_pos_left
      (show 0 < n*z by rw [integral]; positivity)
    exact ⟨by positivity, by positivity, hz, by rw [lhs, rhs, integral]⟩

/-- A square-divisible period supplies all three positive denominators.
No primality, coprimality or squarefree hypothesis is required. -/
theorem fromSquare {p n a b q : ℕ} (hp : 0 < p) (square : n ∣ a^2)
    (period : b + 8*n = q*a) (step : 96*b = p+q) :
    n ∣ 3*p*a*b ∧ ∃ z, n*z = 3*p*a*b ∧ Decomposition p (24*b) (24*p*a) z := by
  have integral := (productDvdIff (p := p) period).mpr
    (square.trans (Nat.dvd_mul_left _ _))
  refine ⟨integral, ?_⟩
  obtain ⟨z, hz⟩ := integral
  exact ⟨z, hz.symm, (decompositionIff hp period step).mpr hz.symm⟩

/-- The two linear factors have an explicit norm whenever the integer
parameter satisfies the period equation. -/
theorem factorIdentity {l m v t p : ℤ} (period : t*(96*l*m*v-p) = v+8*m) :
    (96*l*m*t-1)*(12*l*v*t-1) = 12*l*p*t^2+1 := by
  linear_combination 12*l*t*period

/-- A hit on the first factor forces the complementary factor to hit the
smaller modulus. Both factors come from the same norm. -/
theorem complementaryFactor {l p t h j : ℕ} (factor : h*j = 12*l*p*t^2+1)
    (hit : 96*l*t ∣ h+1) : 12*l*t ∣ j+1 := by
  have small : 12*l*t ∣ h+1 := (show 12*l*t ∣ 96*l*t from ⟨8, by ring⟩).trans hit
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right (12*l*t) (p*t))).mpr
  have total : (12*l*t)*(p*t)+(j+1) = (h+1)*j := by
    rw [add_mul, factor]
    ring
  rw [total]
  exact small.trans (Nat.dvd_mul_right _ _)

/-- The divisor and one congruence suffice to recover positive natural
coordinates, the original table factorization and all three denominators. -/
theorem fromNormDivisor {l p t h : ℕ} (hl : 0 < l) (hp : 0 < p) (ht : 0 < t)
    (factor : h ∣ 12*l*p*t^2+1) (hit : 96*l*t ∣ h+1) :
    ∃ j m v q : ℕ, 0 < m ∧ 0 < v ∧ 0 < q ∧ h*j = 12*l*p*t^2+1 ∧
      h+1 = 96*l*t*m ∧ j+1 = 12*l*t*v ∧
      q*t = v+8*m ∧ 96*l*m*v = p+q ∧ q*h = p+768*l*m^2 ∧
      Decomposition p (24*l*m*v) (24*p*l*m*t) (3*p*l*t*v) := by
  obtain ⟨j, hj⟩ := factor
  obtain ⟨v, hv⟩ := complementaryFactor hj.symm hit
  obtain ⟨m, hm⟩ := hit
  have mpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have vpos : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have scaled : (96*l*m*v)*t = p*t+(v+8*m) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 12*l*t)
    apply Nat.add_right_cancel (m := 1)
    calc
      _ = (96*l*t*m)*(12*l*t*v)+1 := by ring
      _ = (h+1)*(j+1)+1 := by rw [← hm, ← hv]
      _ = h*j+((h+1)+(j+1)) := by ring
      _ = _ := by rw [← hj, hm, hv]; ring
  have excess : p < 96*l*m*v := by
    by_contra! le
    have bound := Nat.mul_le_mul_right t le
    omega
  let q := 96*l*m*v-p
  have qpos : 0 < q := Nat.sub_pos_of_lt excess
  have step : 96*l*m*v = p+q := by dsimp [q]; omega
  have period : q*t = v+8*m := by
    rw [step, add_mul] at scaled
    exact Nat.add_left_cancel scaled
  have original : q*h = p+768*l*m^2 := by
    have addQ : q*h+q = (p+768*l*m^2)+q := by
      calc
        _ = q*(h+1) := by ring
        _ = 96*l*m*(q*t) := by rw [hm]; ring
        _ = (96*l*m*v)+768*l*m^2 := by rw [period]; ring
        _ = _ := by rw [step]; ring
    exact Nat.add_right_cancel addQ
  have arm : l*m*v + 8*(l*m^2) = q*(l*m*t) := by
    calc
      _ = l*m*(v+8*m) := by ring
      _ = _ := by rw [← period]; ring
  have first : 96*(l*m*v) = p+q := by simpa only [mul_assoc] using step
  refine ⟨j, m, v, q, mpos, vpos, qpos, hj.symm, hm, hv, period, step, original, ?_⟩
  simpa only [mul_assoc] using
    (decompositionIff (z := 3*p*l*t*v) hp arm first).mpr (by ring)

/-- Keeping the same table and its two quotient equations fixes the sum
of the complementary factor and the shift exactly. -/
theorem tableSum {p m s Q R C j v f : ℕ} (hp : 0 < p)
    (table : p + 768*m^2*s = Q*R*C) (step : p + Q*R*j = 96*m*s*v)
    (period : v + 8*m = Q*R*f) : C+j = 96*m*s*f := by
  have hQR : 0 < Q*R := Nat.pos_of_mul_pos_right
    (show 0 < Q*R*C by rw [← table]; positivity)
  apply Nat.eq_of_mul_eq_mul_left hQR
  calc
    Q*R*(C+j) = (p + Q*R*j) + 768*m^2*s := by rw [mul_add, ← table]; ring
    _ = (96*m*s)*(v + 8*m) := by rw [step]; ring
    _ = Q*R*(96*m*s*f) := by rw [period]; ring

/-- A shift coprime to the scale divides the table cofactor precisely
when it divides the quotient in the period equation. -/
theorem tableDvdIff {p m s Q R C j v f : ℕ} (hp : 0 < p)
    (table : p + 768*m^2*s = Q*R*C) (step : p + Q*R*j = 96*m*s*v)
    (period : v + 8*m = Q*R*f) (unit : j.Coprime (96*m*s)) : j ∣ C ↔ j ∣ f := by
  calc
    j ∣ C ↔ j ∣ C+j := Nat.dvd_add_iff_left (dvd_refl j)
    _ ↔ j ∣ (96*m*s)*f := by rw [tableSum hp table step period]
    _ ↔ j ∣ f := ⟨unit.dvd_of_dvd_mul_left, fun h => h.trans (Nat.dvd_mul_left _ _)⟩

/-- Divisibility in the second quotient yields the three denominators
with the exact parameter `f/j`. This direction needs no coprimality. -/
theorem fromTableQuotient {p m s Q R j v f : ℕ} (hp : 0 < p)
    (step : p + Q*R*j = 96*m*s*v) (period : v + 8*m = Q*R*f) (hit : j ∣ f) :
    Decomposition p (24*s*m*v) (24*p*s*m*(f/j)) (3*p*s*(f/j)*v) := by
  have arm : s*m*v + 8*(s*m^2) = (Q*R*j)*(s*m*(f/j)) := by
    calc
      _ = s*m*(v + 8*m) := by ring
      _ = s*m*(Q*R*(j*(f/j))) := by rw [period, Nat.mul_div_cancel_left' hit]
      _ = _ := by ring
  have first : 96*(s*m*v) = p + Q*R*j := by rw [step]; ring
  simpa only [mul_assoc] using
    (decompositionIff (z := 3*p*s*(f/j)*v) hp arm first).mpr (by ring)

end ErdosStraus.SquarePeriod
