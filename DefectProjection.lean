import UnifiedEndpoint

/-! # Defect projection, normalization and an obstruction shared by both types

The statements are local to supplied rows. They do not assume that a successful
row exists for a given prime. The shifts are specified by addition, so that
subtraction in the natural numbers never hides a sign condition.
-/

namespace ErdosStraus.DefectProjection

variable {V w e D q : ℕ}

/-- Every divisor of the shift tests exactly the same two congruences. -/
theorem testIff (pos : 1 ≤ D) (unit : V.Coprime e)
    (state : V ∣ 4 * w + e * D) (div : q ∣ V) :
    q ∣ 4 * w + e ↔ q ∣ D - 1 := by
  have sum : q ∣ 4 * w + e + e * (D - 1) := by
    rw [Nat.add_assoc, show e + e * (D - 1) = e * D by
      rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]]
    exact div.trans state
  constructor
  · intro h
    exact (unit.of_dvd_left div).dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right h).mpr sum)
  · intro h
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h e)).mpr sum

/-- The reduced denominator of the phase depends only on the defect modulo V. -/
theorem defectGcd (pos : 1 ≤ D) (unit : V.Coprime e)
    (state : V ∣ 4 * w + e * D) :
    V.gcd (4 * w + e) = V.gcd (D - 1) := by
  apply Nat.dvd_antisymm
  · have h := Nat.gcd_dvd_left V (4 * w + e)
    exact Nat.dvd_gcd h ((testIff pos unit state h).mp (Nat.gcd_dvd_right _ _))
  · have h := Nat.gcd_dvd_left V (D - 1)
    exact Nat.dvd_gcd h ((testIff pos unit state h).mpr (Nat.gcd_dvd_right _ _))

/-- The same reduction applies to each divisor, including the full modulus. -/
theorem divisorGcd (pos : 1 ≤ D) (unit : V.Coprime e)
    (state : V ∣ 4 * w + e * D) (div : q ∣ V) :
    q.gcd (4 * w + e) = q.gcd (D - 1) :=
  defectGcd pos (unit.of_dvd_left div) (div.trans state)

/-- Defect two always leaves the full denominator. -/
theorem defectTwo (unit : V.Coprime e) (state : V ∣ 4 * w + e * 2) :
    V / V.gcd (4 * w + e) = V := by
  rw [defectGcd (by decide : 1 ≤ 2) unit state]
  simp

variable {c a k d g R L : ℕ}

/-- A common scale gives a positive integral determinant when d and a are positive. -/
theorem normalizedGap (shift : g * R + d = 4 * c * a * k)
    (row : g * L = 4 * c * a ^ 2 + e) :
    g * (k * L - a * R) = d * a + e * k := by
  have cross : g * (k * L) = g * (a * R) + (d * a + e * k) := by
    calc
      g * (k * L) = g * L * k := by ring
      _ = 4 * c * a * k * a + e * k := by rw [row]; ring
      _ = g * (a * R) + (d * a + e * k) := by rw [← shift]; ring
  rw [Nat.mul_sub, cross, Nat.add_sub_cancel_left]

/-- Fixing the two reduced coordinates fixes a multiple of 4ca. -/
theorem normalizedProduct (shift : g * R + d = 4 * c * a * k)
    (row : g * L = 4 * c * a ^ 2 + e) :
    d * L + e * R = 4 * c * a * (k * L - a * R) := by
  have cross : 4 * c * a * (k * L) = 4 * c * a * (a * R) + (d * L + e * R) := by
    calc
      4 * c * a * (k * L) = (g * R + d) * L := by rw [shift]; ring
      _ = g * L * R + d * L := by ring
      _ = 4 * c * a * (a * R) + (d * L + e * R) := by rw [row]; ring
  rw [Nat.mul_sub, cross, Nat.add_sub_cancel_left]

/-- In particular there is a positive cofactor in the normalized product. -/
theorem normalizedPositive (hd : 0 < d) (ha : 0 < a)
    (shift : g * R + d = 4 * c * a * k)
    (row : g * L = 4 * c * a ^ 2 + e) : 0 < k * L - a * R := by
  have h : 0 < g * (k * L - a * R) := by
    rw [normalizedGap shift row]
    exact Nat.add_pos_left (Nat.mul_pos hd ha) _
  exact Nat.pos_of_mul_pos_left h

variable {m s H i J : ℕ}

/-- The two divisibility tests cannot both pass at the same large label. -/
theorem excludeOtherTest (hc : 0 < c) (hh : 0 < H) (hj : 0 < J)
    (label : d = H + i * m) (pair : m * s = 4 * c * d * H + 1)
    (bound : J ≤ i) : ¬ s ∣ d + J := by
  have gt : 4 * c * H * J < s := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    calc
      m * (4 * c * H * J) = 4 * c * (J * m) * H := by ring
      _ ≤ 4 * c * d * H := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        rw [label]
        exact le_trans (Nat.mul_le_mul_right m bound) (Nat.le_add_left _ _)
      _ < m * s := by rw [pair]; omega
  have big : 1 < 4 * c * H * J := by
    have : 0 < c * H * J := Nat.mul_pos (Nat.mul_pos hc hh) hj
    rw [show 4 * c * H * J = 4 * (c * H * J) by ring]
    omega
  intro h
  have total : s ∣ m * s + (4 * c * H * J - 1) := by
    rw [pair, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt big)]
    rw [show 4 * c * d * H + 4 * c * H * J = 4 * c * H * (d + J) by ring]
    exact dvd_mul_of_dvd_right h _
  have dvd : s ∣ 4 * c * H * J - 1 :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_left s m)).mpr total
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt big) dvd
  omega

/-- The bound follows from the order on the two outside labels in the first test. -/
theorem excludeFromOrder (hc : 0 < c) (hh : 0 < H) (hj : 0 < J)
    (label : d = H + i * m) (pair : m * s = 4 * c * d * H + 1)
    (small : 2 * H < m) (other : a + H = m * J) (order : a ≤ d) :
    ¬ s ∣ d + J := by
  apply excludeOtherTest hc hh hj label pair
  by_contra h
  have hle := Nat.mul_le_mul_left m (show i + 1 ≤ J by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m i] at hle
  omega

open ErdosStraus.Universal ErdosStraus.Upstream

variable {Z W p v : ℕ}

/-- Scaling both endpoints by v turns the product test into the unified equation. -/
theorem scaledCleared (split : d * e = p) (sum : Z + W = m * v)
    (balance : 4 * Z * W = d * m + e * g) (product : g * H = Z * W) :
    4 * (e * (Z * v)) * (e * (W * v)) * (d * H) =
      p * ((e * (Z * v)) * (e * (W * v)) + (e * (Z * v)) * (d * H) +
        (e * (W * v)) * (d * H)) := by
  apply ErdosStraus.UnifiedEndpoint.cleared (A := g * v ^ 2) split
  · calc
      g * v ^ 2 * H = g * H * v ^ 2 := by ring
      _ = Z * v * (W * v) := by rw [product]; ring
  · calc
      4 * (Z * v) * (W * v) = 4 * Z * W * v ^ 2 := by ring
      _ = d * (m * v) * v + e * (g * v ^ 2) := by rw [balance]; ring
      _ = _ := by rw [← sum]; ring

/-- A positive scaled pair gives the three specified denominators for either split. -/
theorem scaledDecomposition (hp : 0 < p) (hz : 0 < Z) (hw : 0 < W) (hv : 0 < v)
    (split : d * e = p) (sum : Z + W = m * v)
    (balance : 4 * Z * W = d * m + e * g) (product : g * H = Z * W) :
    Decomposition p (e * (Z * v)) (e * (W * v)) (d * H) := by
  have hde : 0 < d * e := split.symm ▸ hp
  have he := Nat.pos_of_mul_pos_left hde
  have hh : 0 < H := Nat.pos_of_mul_pos_left (product.symm ▸ Nat.mul_pos hz hw)
  exact ⟨Nat.mul_pos he (Nat.mul_pos hz hv), Nat.mul_pos he (Nat.mul_pos hw hv),
    Nat.mul_pos (Nat.pos_of_mul_pos_right hde) hh, scaledCleared split sum balance product⟩

/-- Specialize the balance to the first pattern of denominators. -/
theorem scaledFirst (hp : 0 < p) (hz : 0 < Z) (hw : 0 < W) (hv : 0 < v)
    (sum : Z + W = m * v) (balance : 4 * Z * W = p * m + g)
    (product : g * H = Z * W) :
    Decomposition p (Z * v) (W * v) (p * H) := by
  simpa only [one_mul] using scaledDecomposition (g := g) hp hz hw hv
    (Nat.mul_one p) sum (by simpa only [one_mul] using balance) product

/-- Specialize the balance to the second pattern of denominators. -/
theorem scaledSecond (hp : 0 < p) (hz : 0 < Z) (hw : 0 < W) (hv : 0 < v)
    (sum : Z + W = m * v) (balance : 4 * Z * W = p * g + m)
    (product : g * H = Z * W) :
    Decomposition p (p * Z * v) (p * W * v) H := by
  simpa only [one_mul, mul_assoc] using scaledDecomposition (g := g) hp hz hw hv
    (Nat.one_mul p) sum (by simpa only [one_mul, Nat.add_comm] using balance) product

/-- Supply divisibility in place of H and pass directly to the ordered prime target. -/
theorem orderedScaled (prime : p.Prime) (res : p % 4 = 1)
    (hz : 0 < Z) (hw : 0 < W) (hv : 0 < v) (split : d * e = p)
    (sum : Z + W = m * v) (balance : 4 * Z * W = d * m + e * g)
    (div : g ∣ Z * W) : OrderedTarget p := by
  apply (strictIffOrderedTarget prime.pos).mp
  exact ErdosStraus.Order.strictOfPrimeDivisors res prime.eq_one_or_self_of_dvd
    (scaledDecomposition prime.pos hz hw hv split sum balance (Nat.mul_div_cancel' div))

end ErdosStraus.DefectProjection
