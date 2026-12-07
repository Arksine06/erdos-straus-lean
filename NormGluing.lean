import UniversalGlue

/-!
# Recovering denominators from two divisors

Let 4A = p + h. After choosing A, it remains to decompose h/(pA) as two
unit fractions. If a and b divide pA and h divides a+b, put t = (a+b)/h.
The two additional denominators are (pA/a)t and (pA/b)t.
-/

namespace ErdosStraus.Norm
open ErdosStraus.Universal

/-- Explicit denominators for a pair of divisors at the same input. -/
theorem fromDivisorPair {p A h a b : Nat} (hp : 0 < p) (hA : 0 < A)
    (step : 4 * A = p + h) (da : a ∣ p * A) (db : b ∣ p * A) (hit : h ∣ a + b) :
    Decomposition p A ((p * A / a) * ((a + b) / h)) ((p * A / b) * ((a + b) / h)) := by
  let u := p * A / a
  let v := p * A / b
  let t := (a + b) / h
  have hu : a * u = p * A := Nat.mul_div_cancel' da
  have hv : b * v = p * A := Nat.mul_div_cancel' db
  have ht : h * t = a + b := Nat.mul_div_cancel' hit
  have hpa := Nat.mul_pos hp hA
  have hap : 0 < a := Nat.pos_of_mul_pos_right (hu ▸ hpa)
  have hup : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hpa)
  have hvp : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ hpa)
  have htp : 0 < t := Nat.pos_of_mul_pos_left (show 0 < h * t by rw [ht]; omega)
  have crossA : a * (u * v * t) = (p * A) * (v * t) := by
    calc
      _ = (a * u) * (v * t) := by ac_rfl
      _ = _ := by rw [hu]
  have crossB : b * (u * v * t) = (p * A) * (u * t) := by
    calc
      _ = (b * v) * (u * t) := by ac_rfl
      _ = _ := by rw [hv]
  have split : h * ((u * t) * (v * t)) = (p * A) * (u * t + v * t) := by
    calc
      _ = (h * t) * (u * v * t) := by ac_rfl
      _ = (a + b) * (u * v * t) := by rw [ht]
      _ = _ := by rw [Nat.add_mul, crossA, crossB, Nat.mul_add]; ac_rfl
  refine ⟨hA, Nat.mul_pos hup htp, Nat.mul_pos hvp htp, ?_⟩
  change 4 * A * (u * t) * (v * t) =
    p * (A * (u * t) + A * (v * t) + (u * t) * (v * t))
  calc
    _ = (4 * A) * ((u * t) * (v * t)) := by ac_rfl
    _ = p * ((u * t) * (v * t)) + (p * A) * (u * t + v * t) := by
      rw [step, Nat.add_mul, split]
    _ = _ := by simp only [Nat.mul_add]; ac_rfl

/-- A factor of N combines with H, even when the two have common factors. -/
theorem complementaryDivisibility {N z Q p H m a b : Nat}
    (factor : N = z * Q) (identity : m * (a + b) = H * (N + p * z))
    (coprime : Nat.gcd m (H * z) = 1) : H * z ∣ a + b := by
  apply (show Nat.Coprime m (H * z) from coprime).symm.dvd_of_dvd_mul_left
  refine ⟨Q + p, ?_⟩
  rw [identity, factor]
  simp only [Nat.mul_add]
  ac_rfl

/-- The complementary factor identity feeds the reconstruction directly. -/
theorem fromComplementaryFactor {p A a b N z Q H m : Nat}
    (hp : 0 < p) (hA : 0 < A) (step : 4 * A = p + H * z)
    (da : a ∣ p * A) (db : b ∣ p * A)
    (factor : N = z * Q) (identity : m * (a + b) = H * (N + p * z))
    (coprime : Nat.gcd m (H * z) = 1) :
    ∃ x y, Decomposition p A x y :=
  ⟨_, _, fromDivisorPair hp hA step da db (complementaryDivisibility factor identity coprime)⟩

end ErdosStraus.Norm
