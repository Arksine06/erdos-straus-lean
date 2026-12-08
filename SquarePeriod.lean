import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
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

/-- Eliminating the square part of a table identifies the difference from
the new norm as an explicit multiple of the proposed divisor. -/
theorem normTransfer {p m s b E t h : ℕ} (square : b*s = E^2)
    (period : h+1 = 96*m*E*t) :
    (12*b*t^2)*(p+768*m^2*s) = (12*b*p*t^2+1) + h*(h+2) := by
  calc
    _ = 12*b*p*t^2 + 9216*m^2*(b*s)*t^2 := by ring
    _ = 12*b*p*t^2 + (96*m*E*t)^2 := by rw [square]; ring
    _ = _ := by rw [← period]; ring

/-- A norm divisor belongs to the original table exactly when the sum of
the two norm factors plus two is divisible by the full scaled modulus.
The equivalence keeps shared prime powers of the divisor and the outer modulus. -/
theorem tableDvdIffNormPair {p m s b E t h Q A : ℕ}
    (square : b*s = E^2) (period : h+1 = 96*m*E*t)
    (table : Q*A = p+768*m^2*s) (scalePos : 0 < 12*b*t^2*Q) :
    h ∣ A ↔ ∃ j, h*j = 12*b*p*t^2+1 ∧ 12*b*t^2*Q ∣ j+h+2 := by
  have transfer := normTransfer (p := p) square period
  rw [← table, ← mul_assoc] at transfer
  have hpos : 0 < h := by
    rw [show 96*m*E*t = 96*(m*E*t) by ring] at period
    omega
  constructor
  · rintro ⟨k, hk⟩
    have full : h ∣ (12*b*t^2*Q)*A :=
      (show h ∣ A from ⟨k, hk⟩).trans (Nat.dvd_mul_left _ _)
    rw [transfer] at full
    obtain ⟨j, hj⟩ := (Nat.dvd_add_iff_left (Nat.dvd_mul_right h (h+2))).mpr full
    refine ⟨j, hj.symm, k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      h*(j+h+2) = (12*b*p*t^2+1)+h*(h+2) := by rw [hj]; ring
      _ = _ := by rw [← transfer, hk]; ring
  · rintro ⟨j, hj, k, hk⟩
    refine ⟨k, Nat.eq_of_mul_eq_mul_left scalePos ?_⟩
    calc
      (12*b*t^2*Q)*A = h*(j+h+2) := by rw [transfer, ← hj]; ring
      _ = _ := by rw [hk]; ring

/-- Coprimality with the outer table modulus alone suffices to test an
actual table divisor against the norm without a second congruence. -/
theorem tableDvdIffNormOfCoprime {p m s b E t h Q A : ℕ}
    (square : b*s = E^2) (period : h+1 = 96*m*E*t)
    (table : Q*A = p+768*m^2*s) (unit : h.Coprime Q) :
    h ∣ A ↔ h ∣ 12*b*p*t^2+1 := by
  have scalar : 12*b*t^2 ∣ (h+1)^2 := by
    refine ⟨768*m^2*s, ?_⟩
    rw [period, show 12*b*t^2*(768*m^2*s) = 9216*m^2*(b*s)*t^2 by ring, square]
    ring
  have adjacent : h.Coprime (h+1) := Nat.coprime_self_add_right.mpr (by simp)
  have scalarUnit := (adjacent.pow_right 2).of_dvd_right scalar
  have transfer := normTransfer (p := p) square period
  rw [← table] at transfer
  calc
    h ∣ A ↔ h ∣ Q*A := ⟨fun hit => hit.trans (Nat.dvd_mul_left _ _),
      unit.dvd_of_dvd_mul_left⟩
    _ ↔ h ∣ (12*b*t^2)*(Q*A) := ⟨fun hit => hit.trans (Nat.dvd_mul_left _ _),
      scalarUnit.dvd_of_dvd_mul_left⟩
    _ ↔ _ := by rw [transfer]; exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right h (h+2))).symm

/-- One of the four square roots of one modulo 2783 always makes the
candidate divisor coprime to the outer modulus throughout the chosen class. -/
theorem unitRootChoice (x : ℕ) :
    ∃ w : ℕ, w^2 ≡ 1 [MOD 2783] ∧
      ∀ h : ℕ, h+1 ≡ w*x [MOD 2783] → h.Coprime 2783 := by
  have choose (w : ℕ) (root : w^2 ≡ 1 [MOD 2783])
      (at11 : w*x % 11 ≠ 1) (at23 : w*x % 23 ≠ 1) :
      w^2 ≡ 1 [MOD 2783] ∧ ∀ h : ℕ, h+1 ≡ w*x [MOD 2783] → h.Coprime 2783 := by
    refine ⟨root, ?_⟩
    intro h compatible
    have h11 := compatible.of_dvd (by decide : 11 ∣ 2783)
    have h23 := compatible.of_dvd (by decide : 23 ∣ 2783)
    change (h+1)%11 = w*x%11 at h11
    change (h+1)%23 = w*x%23 at h23
    have p11 : Nat.Prime 11 := by decide
    have p23 : Nat.Prime 23 := by decide
    exact (p11.coprime_pow_of_not_dvd (m := 2) (by omega)).mul_right
      (p23.coprime_iff_not_dvd.mpr (by omega)).symm
  by_cases h11 : x%11 = 1 <;> by_cases h23 : x%23 = 1
  · exact ⟨2782, choose 2782 (by decide) (by omega) (by omega)⟩
  · exact ⟨967, choose 967 (by decide) (by omega) (by omega)⟩
  · exact ⟨1816, choose 1816 (by decide) (by omega) (by omega)⟩
  · exact ⟨1, choose 1 (by decide) (by simpa using h11) (by simpa using h23)⟩

/-- Keeping the complementary factor fixed, the exact table hit is equivalent
to splitting the given integer into a factor pair with the required period.
The same factor and the same square scale are used in both directions. -/
theorem fixedFactorIff {p s D Q K B w : ℕ} (hp : 0 < p) (hw : 0 < w)
    (step : p + Q*K = 96*s*D*B) :
    (∃ h, Q*K*h = p + 768*s*(D*w)^2 ∧ 96*s*D*w ∣ h+1) ↔
    ∃ v t, B = w*v ∧ v+8*D*w = Q*K*t := by
  have prodPos : 0 < 96*s*D*B := by rw [← step]; positivity
  have scalePos : 0 < 96*s*D := Nat.pos_of_mul_pos_right prodPos
  have Bpos : 0 < B := Nat.pos_of_mul_pos_left prodPos
  constructor
  · rintro ⟨h, table, t, hit⟩
    have sum : B+8*D*w^2 = w*(Q*K*t) := by
      apply Nat.eq_of_mul_eq_mul_left scalePos
      calc
        _ = (p+Q*K)+768*s*(D*w)^2 := by rw [step]; ring
        _ = Q*K*(h+1) := by rw [mul_add, table]; ring
        _ = _ := by rw [hit]; ring
    have factor : w ∣ B := by
      apply (Nat.dvd_add_iff_left (show w ∣ 8*D*w^2 from ⟨8*D*w, by ring⟩)).mpr
      exact ⟨Q*K*t, sum⟩
    obtain ⟨v, pair⟩ := factor
    refine ⟨v, t, pair, Nat.eq_of_mul_eq_mul_left hw ?_⟩
    calc
      w*(v+8*D*w) = B+8*D*w^2 := by rw [pair]; ring
      _ = _ := sum
  · rintro ⟨v, t, pair, period⟩
    have vpos : 0 < v := Nat.pos_of_mul_pos_left (by rwa [← pair] : 0 < w*v)
    have tpos : 0 < t :=
      Nat.pos_of_mul_pos_left (show 0 < Q*K*t by rw [← period]; positivity)
    have hpos : 0 < 96*s*D*w*t := Nat.mul_pos (Nat.mul_pos scalePos hw) tpos
    let h := 96*s*D*w*t-1
    have hit : h+1 = 96*s*D*w*t := by dsimp [h]; omega
    refine ⟨h, Nat.add_right_cancel (m := Q*K) ?_, t, hit⟩
    calc
      Q*K*h+Q*K = Q*K*(h+1) := by ring
      _ = 96*s*D*w*(v+8*D*w) := by rw [hit, period]; ring
      _ = (p+Q*K)+768*s*(D*w)^2 := by rw [step, pair]; ring
      _ = _ := by ring

/-- A compatible factor pair supplies the three positive denominators, with
the original complementary factor and the quotient from its congruence. -/
theorem fromFixedFactorPair {p s D Q K B w v t : ℕ} (hp : 0 < p)
    (step : p + Q*K = 96*s*D*B) (pair : B = w*v)
    (period : v+8*D*w = Q*K*t) :
    Decomposition p (24*s*(D*w)*v) (24*p*s*(D*w)*t) (3*p*s*t*v) := by
  have first : p + Q*K*1 = 96*(D*w)*s*v := by rw [mul_one, step, pair]; ring
  have arm : v+8*(D*w) = Q*K*t := by rw [← period]; ring
  simpa using fromTableQuotient (Q := Q) (R := K) (j := 1) hp first arm (one_dvd t)

/-- A square root of one preserves the prefix divisibility on the same table. -/
theorem liftPrefixRoot {p s D m v : ℕ} (root : m ∣ p+768*s*D^2)
    (unit : v^2 ≡ 1 [MOD m]) : m ∣ p+768*s*(D*v)^2 := by
  apply Nat.modEq_zero_iff_dvd.mp
  have transfer : p+768*s*(D*v)^2 ≡ p+768*s*D^2 [MOD m] := by
    simpa only [mul_pow, ← Nat.mul_assoc, Nat.mul_one] using
      (unit.mul_left (768*s*D^2)).add_left p
  exact transfer.trans (Nat.modEq_zero_iff_dvd.mpr root)

/-- For a compatible prefix, the entire divisibility test is precisely the
test at the remaining coprime factor. -/
theorem fixedBlockIffTerminal {p s D Q a b v : ℕ}
    (cop : (Q*a).Coprime b) (root : Q*a ∣ p+768*s*D^2)
    (unit : v ≡ 1 [MOD Q*a]) :
    Q*a*b ∣ p+768*s*(D*v)^2 ↔ b ∣ p+768*s*(D*v)^2 := by
  have u : v^2 ≡ 1 [MOD Q*a] := by simpa using unit.pow 2
  exact ⟨fun h => (Nat.dvd_mul_left b (Q*a)).trans h,
    fun h => cop.mul_dvd_of_dvd_of_dvd (liftPrefixRoot root u) h⟩

/-- True denotes the color that requires two different pools. -/
def CompatibleColors (leftColor leftPool rightColor rightPool : Bool) : Prop :=
  leftColor = rightColor ∧ (leftColor = true → leftPool ≠ rightPool)

/-- Start in opposite pools. If the first two colors do not give a match,
choose the third pool opposite the first true-colored prefix. Every third
color then matches one of those prefixes. -/
theorem threePrimeColorMatch (a b : Bool) :
    CompatibleColors a false b true ∨
    (∀ c : Bool, CompatibleColors a false c a ∨ CompatibleColors b true c a) := by
  cases a <;> cases b <;> simp [CompatibleColors, Bool.forall_bool]

/-- A unit step reaches a prescribed exponent class from any starting exponent,
using a digit in the interval from zero through h-1. -/
theorem boundedExponentHit {z h : ℕ} (positive : 0 < h) (unit : z.Coprime h)
    (r t : ℕ) : ∃ j < h, r + z*j ≡ t [MOD h] := by
  let target := t+h-r%h
  obtain ⟨x, hx, ht⟩ := Nat.chineseRemainder unit 0 target
  obtain ⟨w, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hx
  refine ⟨w%h, Nat.mod_lt _ positive, ?_⟩
  have correction := (((Nat.mod_modEq w h).mul_left z).trans ht).add_left r
  have reduce := (Nat.mod_modEq r h).symm.add_right target
  calc
    _ ≡ r + target [MOD h] := correction
    _ ≡ r%h + target [MOD h] := reduce
    _ = t+h := by dsimp [target]; have := Nat.mod_lt r positive; omega
    _ ≡ t [MOD h] := by simp [Nat.ModEq]

/-- In a cyclic subgroup generated by g squared, a coprime exponent step
corrects any initial square power to any target square power. The selected
digit also gives an actual divisor if the full prime-power budget divides N. -/
theorem squareQuotientPowerHit {G : Type*} [Group G] (g : G) {h z v N : ℕ}
    (period : orderOf (g^2) = h) (positive : 0 < h) (unit : z.Coprime h)
    (available : v^(h-1) ∣ N) (r t : ℕ) :
    ∃ j < h, v^j ∣ N ∧ (g^2)^r * (g^z)^(2*j) = (g^2)^t := by
  obtain ⟨j, bound, hit⟩ := boundedExponentHit positive unit r t
  refine ⟨j, bound, (pow_dvd_pow v (show j ≤ h-1 by omega)).trans available, ?_⟩
  have step : (g^z)^(2*j) = (g^2)^(z*j) := by
    rw [← pow_mul, ← pow_mul, show z*(2*j) = 2*(z*j) by ring]
  calc
    _ = (g^2)^(r+z*j) := by rw [step, pow_add]
    _ = (g^2)^t := pow_eq_pow_iff_modEq.mpr (period ▸ hit)

/-- A common divisor of two distinct terminals divides their spacing.
Consequently, a divisor larger than the full interval cannot recur. -/
theorem sharedDivisorTerminalSpacing {p A M b₁ b₂ Y : ℕ} (aPos : 0 < A)
    (ordered : b₁ < b₂) (within : b₂ ≤ Y)
    (first : M ∣ p + A*b₁) (second : M ∣ p + A*b₂) :
    M ∣ A*(b₂-b₁) ∧ M ≤ A*(b₂-b₁) ∧ A*(b₂-b₁) ≤ A*Y := by
  have spacing := Nat.dvd_sub second first
  rw [Nat.add_sub_add_left, ← Nat.mul_sub] at spacing
  exact ⟨spacing, Nat.le_of_dvd (Nat.mul_pos aPos (Nat.sub_pos_of_lt ordered)) spacing,
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans within)⟩

/-- Removing one actual prime with negative sign leaves a cofactor of
positive sign. The two-valued assumption is needed only at primes of C. -/
theorem negativeCofactorPrime (χ : ℕ →* ℤ) {C : ℕ} (positive : 0 < C)
    (signs : ∀ r, r.Prime → r ∣ C → χ r = 1 ∨ χ r = -1) (negative : χ C = -1) :
    ∃ r, r.Prime ∧ r ∣ C ∧ χ r = -1 ∧ χ (C/r) = 1 := by
  have allOnes (l : List ℕ) (h : ∀ r ∈ l, χ r = 1) : χ l.prod = 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, map_mul, h a (by simp), one_mul]
      exact ih fun r hr => h r (by simp [hr])
  have existsNegative : ∃ r ∈ C.primeFactorsList, χ r = -1 := by
    by_contra none
    have all : ∀ r ∈ C.primeFactorsList, χ r = 1 := by
      intro r hr
      obtain ⟨prime, divides⟩ := (Nat.mem_primeFactorsList positive.ne').mp hr
      exact (signs r prime divides).resolve_right (fun e => none ⟨r, hr, e⟩)
    have one := allOnes _ all
    rw [Nat.prod_primeFactorsList positive.ne', negative] at one
    contradiction
  obtain ⟨r, hr, sign⟩ := existsNegative
  obtain ⟨prime, divides⟩ := (Nat.mem_primeFactorsList positive.ne').mp hr
  refine ⟨r, prime, divides, sign, ?_⟩
  have split := congrArg χ (Nat.mul_div_cancel' divides)
  rw [map_mul, sign, negative, neg_one_mul] at split
  omega

/-- Either orientation of the single residual factor gives the same
necessary height bound. Take N to be the maximum of the two cleared powers. -/
theorem terminalCofactorHeight {b P H x y N r : ℕ}
    (pPos : 0 < P) (xPos : 0 < x) (rPos : 0 < r) (xBound : x ≤ N) (yBound : y ≤ N)
    (hit : b ∣ P*x*r+H*y ∨ b ∣ P*x+H*y*r) : b ≤ (P+H)*N*r := by
  have extend (k : ℕ) : k*N ≤ k*N*r := by
    calc k*N = k*N*1 := by simp
         _ ≤ k*N*r := Nat.mul_le_mul_left _ rPos
  rcases hit with left | right
  · calc
      b ≤ P*x*r+H*y := Nat.le_of_dvd (by positivity) left
      _ ≤ P*N*r+H*N*r := Nat.add_le_add
        (Nat.mul_le_mul_right r (Nat.mul_le_mul_left P xBound))
        ((Nat.mul_le_mul_left H yBound).trans (extend H))
      _ = _ := by ring
  · calc
      b ≤ P*x+H*y*r := Nat.le_of_dvd (by positivity) right
      _ ≤ P*N*r+H*N*r := Nat.add_le_add
        ((Nat.mul_le_mul_left P xBound).trans (extend P))
        (Nat.mul_le_mul_right r (Nat.mul_le_mul_left H yBound))
      _ = _ := by ring

/-- A stable finite set has odd size exactly when it contains its only
possible fixed point. The hypotheses are needed only on the set. -/
theorem oddCardIffFixedMem {α : Type*} (s : Finset α) (f : α → α) (g : α)
    (stable : ∀ x ∈ s, f x ∈ s) (invol : ∀ x ∈ s, f (f x) = x)
    (fixed : ∀ x ∈ s, f x = x ↔ x = g) : Odd s.card ↔ g ∈ s := by
  classical
  let F : Function.End s := fun x => ⟨f x, stable x x.property⟩
  have paired : F ^ (2^1) = 1 := by
    funext x
    exact Subtype.ext (invol x x.property)
  have parity := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) paired
  rw [Fintype.card_coe] at parity
  have value (x : F.fixedPoints) : (x.val : α) = g :=
    (fixed x.val x.val.property).mp (congrArg Subtype.val x.property)
  by_cases hg : g ∈ s
  · let : Unique F.fixedPoints := {
      default := ⟨⟨g, hg⟩, Subtype.ext ((fixed g hg).mpr rfl)⟩
      uniq := fun x => Subtype.ext (Subtype.ext (value x)) }
    rw [Fintype.card_unique] at parity
    simpa [hg, Nat.odd_iff] using (show s.card % 2 = 1 from parity)
  · let : IsEmpty F.fixedPoints := ⟨fun x => hg (value x ▸ x.val.property)⟩
    rw [Fintype.card_eq_zero] at parity
    have even : s.card % 2 = 0 := parity
    simp [hg, Nat.odd_iff, even]

/-- In a group of odd cardinality, squaring is a bijection, including on a
finite subgroup regarded as a group in its own right. -/
theorem uniqueSquareRootOfOddCard {G : Type*} [Group G] (odd : Odd (Nat.card G)) (t : G) :
    ∃! x : G, x^2 = t := by
  let e : G ≃ G := powCoprime (Nat.coprime_two_right.mpr odd)
  exact ⟨e.symm t, e.apply_symm_apply t,
    fun x h => e.injective (h.trans (e.apply_symm_apply t).symm)⟩

/-- Distinct residues paired by reflection about g have odd total count
precisely when the target g itself is attained. -/
theorem oddReflectionCardIff {G : Type*} [CommGroup G] (odd : Odd (Nat.card G))
    (s : Finset G) (g : G) (stable : ∀ x ∈ s, g^2/x ∈ s) :
    Odd s.card ↔ g ∈ s := by
  apply oddCardIffFixedMem s (fun x => g^2/x) g stable (fun x _ => div_div_cancel _ x)
  intro x _
  constructor
  · intro fixed
    have same : g^2 = x^2 := by simpa [pow_two] using congrArg (fun y => y*x) fixed
    exact (powCoprime (G := G) (Nat.coprime_two_right.mpr odd)).injective same.symm
  · rintro rfl
    simp [pow_two]

end ErdosStraus.SquarePeriod
