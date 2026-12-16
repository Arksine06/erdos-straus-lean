import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

/-! # Integer identities for the Type II energy

The residual is signed, so all equations use integers. An exact hit has
zero residual. A common divisor of the modulus and residual need not give
a hit.
-/

namespace ErdosStraus.SecondEnergy

def shift (p c b J : ℤ) : ℤ := 4 * c * b * J - p

def modulus (p c b : ℤ) : ℤ := p + 4 * c * b ^ 2

def residual (p c b J k : ℤ) : ℤ := b + J - k * shift p c b J

theorem residualLinear (p c b J k : ℤ) :
    residual p c b J k = b + k * p - (4 * c * b * k - 1) * J := by
  unfold residual shift
  ring

theorem factorization (p c b J k : ℤ) :
    (4 * c * b * k - 1) * (4 * c * J * k - 1) =
      4 * c * k ^ 2 * p + 1 - 4 * c * k * residual p c b J k := by
  unfold residual shift
  ring

theorem exactIff {p c b J k : ℤ} (hc : c ≠ 0) (hk : k ≠ 0) :
    (4 * c * b * k - 1) * (4 * c * J * k - 1) = 4 * c * k ^ 2 * p + 1 ↔
      residual p c b J k = 0 := by
  rw [factorization, sub_eq_self]
  simp [hc, hk]

theorem complementaryProduct (p c b J k : ℤ) :
    modulus p c b - 4 * c * b * residual p c b J k =
      shift p c b J * (4 * c * b * k - 1) := by
  unfold modulus residual shift
  ring

/-- Two congruences impose the same divisor on the modulus and the
residual for every J. Neither primality nor a nonzero residual is assumed. -/
theorem commonDivisor {p c L u q : ℤ} (J : ℤ)
    (hc : q ∣ 4 * c * L ^ 2 * p + 1) (hu : q ∣ u + p) :
    q ∣ 4 * c * (L * u) * L - 1 ∧
    q ∣ modulus p c (L * u) ∧ q ∣ residual p c (L * u) J L := by
  have h : q ∣ 4 * c * (L * u) * L - 1 := by
    rw [show 4 * c * (L * u) * L - 1 =
      4 * c * L ^ 2 * (u + p) - (4 * c * L ^ 2 * p + 1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hu _) hc
  refine ⟨h, ?_, ?_⟩
  · rw [show modulus p c (L * u) =
      p * (4 * c * L ^ 2 * p + 1) + 4 * c * L ^ 2 * (u - p) * (u + p) by
        unfold modulus
        ring]
    exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hu _)
  · rw [residualLinear, ← mul_add]
    exact dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_left h _)

/-- Write the original b, J, k as t times the new variables. The shift
and modulus stay fixed, while the old residual is t times the new one. -/
theorem scaling (p c b J k t : ℤ) :
    shift p c (t * b) (t * J) = shift p (c * t ^ 2) b J ∧
    modulus p c (t * b) = modulus p (c * t ^ 2) b ∧
    residual p c (t * b) (t * J) (t * k) =
      t * residual p (c * t ^ 2) b J k := by
  unfold residual shift modulus
  constructor
  · ring
  constructor <;> ring

/-- Positive residuals below half the shift remain in that interval.
In particular, the new k still satisfies the nearest-integer test. -/
theorem scaledWindow {p c b J k t : ℤ} (ht : 1 ≤ t)
    (hp : 0 < residual p c (t * b) (t * J) (t * k))
    (hs : 2 * residual p c (t * b) (t * J) (t * k) <
      shift p c (t * b) (t * J)) :
    0 < residual p (c * t ^ 2) b J k ∧
      2 * residual p (c * t ^ 2) b J k < shift p (c * t ^ 2) b J := by
  obtain ⟨hsame, _, hr⟩ := scaling p c b J k t
  rw [hr] at hp hs
  rw [hsame] at hs
  have hpos : 0 < residual p (c * t ^ 2) b J k :=
    pos_of_mul_pos_right hp (by omega)
  have hle := mul_le_mul_of_nonneg_right ht hpos.le
  rw [one_mul] at hle
  exact ⟨hpos, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by decide)) hs⟩

/-- Split L as t*k. The two imposed congruences still apply after scaling. -/
theorem scaledDivisor {p c t k u q : ℤ} (J : ℤ)
    (hc : q ∣ 4 * c * (t * k) ^ 2 * p + 1) (hu : q ∣ u + p) :
    q ∣ modulus p (c * t ^ 2) (k * u) ∧
      q ∣ residual p (c * t ^ 2) (k * u) J k := by
  have h : q ∣ 4 * (c * t ^ 2) * k ^ 2 * p + 1 := by
    rw [show 4 * (c * t ^ 2) * k ^ 2 * p + 1 =
      4 * c * (t * k) ^ 2 * p + 1 by ring]
    exact hc
  exact (commonDivisor J h hu).2

end ErdosStraus.SecondEnergy
