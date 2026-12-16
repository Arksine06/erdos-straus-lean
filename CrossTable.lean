import DualTable

/-! # A common divisor on two coordinates

For two prescribed denominators X and p*N, the remaining unit fraction
exists precisely when the determinant D divides gcd(N,X)^2. The second
part transports one modular inverse identity across all factorizations
of its second entry. No distribution hypothesis is used.
-/

namespace ErdosStraus.CrossTable

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p q m X N D A z r E Y : ℕ}

/-- Two exact identities relating the coordinates and their determinant. -/
theorem coordinates (left : 4*N = p*m+1) (right : 4*X = p+q)
    (det : 4*D+1 = m*q) :
    N+D = m*X ∧ q*N = X+p*D := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4*(N+D) = p*m+(4*D+1) := by rw [Nat.mul_add, left]; ring
      _ = m*(p+q) := by rw [det]; ring
      _ = 4*(m*X) := by rw [← right]; ring
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4*(q*N) = q*(4*N) := by ring
      _ = p*(m*q)+q := by rw [left]; ring
      _ = (p+q)+4*(p*D) := by rw [← det]; ring
      _ = 4*(X+p*D) := by rw [← right]; ring

/-- In these coordinates, testing the full product costs nothing
compared with testing the square of the common content. -/
theorem productIffCommonSquare (left : 4*N = p*m+1) (right : 4*X = p+q)
    (det : 4*D+1 = m*q) :
    D ∣ N*X ↔ D ∣ (Nat.gcd N X)^2 := by
  obtain ⟨a, b⟩ := coordinates left right det
  rw [pow_two]
  constructor
  · intro h
    have hNN : D ∣ N*N := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left D N)).mpr
      rw [← Nat.mul_add, a, show N*(m*X) = N*X*m by ring]
      exact h.trans (Nat.dvd_mul_right _ _)
    have hXX : D ∣ X*X := by
      apply (Nat.dvd_add_iff_left (show D ∣ p*D*X from ⟨p*X, by ring⟩)).mpr
      rw [← Nat.add_mul, ← b, Nat.mul_assoc]
      exact h.trans (Nat.dvd_mul_left _ _)
    have hN := Nat.dvd_gcd hNN h
    have hX := Nat.dvd_gcd (show D ∣ X*N by rwa [Nat.mul_comm]) hXX
    rw [Nat.gcd_mul_left] at hN hX
    have both := Nat.dvd_gcd hN hX
    rw [Nat.gcd_mul_right] at both
    exact both
  · intro h
    exact h.trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left N X) (Nat.gcd_dvd_right N X))

/-- A third denominator Y is forced by the exact product D*Y = N*X. -/
theorem fixedThirdIff (hp : 0 < p) (hN : 0 < N) (hX : 0 < X)
    (left : 4*N = p*m+1) (right : 4*X = p+q) (det : 4*D+1 = m*q) :
    Decomposition p X (p*N) Y ↔ D*Y = N*X := by
  have b := (coordinates left right det).2
  have eq : 4*X*(p*N)*Y = p*(X*Y+p*N*Y+p*(D*Y)) := by
    calc
      _ = p*(p*N*Y+(q*N)*Y) := by rw [right]; ring
      _ = _ := by rw [b]; ring
  have rhs : p*(X*(p*N)+X*Y+p*N*Y) = p*(X*Y+p*N*Y+p*(N*X)) := by ring
  constructor
  · rintro ⟨_, _, _, claim⟩
    rw [eq, rhs] at claim
    exact Nat.eq_of_mul_eq_mul_left hp
      (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hp claim))
  · intro h
    have pos : 0 < D*Y := h.symm ▸ Nat.mul_pos hN hX
    refine ⟨hX, Nat.mul_pos hp hN, Nat.pos_of_mul_pos_left pos, ?_⟩
    rw [eq, rhs, h]

/-- Exact criterion for completion on this pair of coordinates. -/
theorem completionIffCommonSquare (hp : 0 < p) (hN : 0 < N) (hX : 0 < X)
    (left : 4*N = p*m+1) (right : 4*X = p+q) (det : 4*D+1 = m*q) :
    (∃ Y, Decomposition p X (p*N) Y) ↔ D ∣ (Nat.gcd N X)^2 := by
  rw [← productIffCommonSquare left right det]
  exact ⟨fun ⟨Y,h⟩ => ⟨Y, ((fixedThirdIff hp hN hX left right det).mp h).symm⟩,
    fun ⟨Y,h⟩ => ⟨Y, (fixedThirdIff hp hN hX left right det).mpr h.symm⟩⟩

/-- The inverse pair fixes m = A+z, N = A*X and D = z*X. -/
theorem inverseCoordinates (pair : q*A = 1+p*z) (right : 4*X = p+q) :
    4*(A*X) = p*(A+z)+1 ∧ 4*(z*X)+1 = (A+z)*q := by
  constructor
  · calc
      _ = A*(4*X) := by ring
      _ = p*A+q*A := by rw [right]; ring
      _ = _ := by rw [pair]; ring
  · calc
      _ = z*(4*X)+1 := by ring
      _ = 1+p*z+z*q := by rw [right]; ring
      _ = _ := by rw [← pair]; ring

/-- The remaining fraction is z/(A*X). -/
theorem inverseThirdIff (hp : 0 < p) (pair : q*A = 1+p*z) (right : 4*X = p+q) :
    Decomposition p X (p*(A*X)) Y ↔ z*Y = A*X := by
  have hX : 0 < X := by omega
  have hA : 0 < A := Nat.pos_of_mul_pos_left (show 0 < q*A by omega)
  obtain ⟨left, det⟩ := inverseCoordinates pair right
  rw [fixedThirdIff hp (Nat.mul_pos hA hX) hX left right det,
      show z*X*Y = z*Y*X by ring]
  exact ⟨Nat.eq_of_mul_eq_mul_right hX, fun h => by rw [h]⟩

/-- The inverse identity makes A coprime to z, so precisely z must divide X. -/
theorem inverseCompletionIff (hp : 0 < p) (pair : q*A = 1+p*z) (right : 4*X = p+q) :
    (∃ Y, Decomposition p X (p*(A*X)) Y) ↔ z ∣ X := by
  have cop : z.Coprime A := by
    have h : z.Coprime (q*A) := by
      rw [pair, Nat.coprime_add_mul_right_right]
      simp
    exact (Nat.coprime_mul_iff_right.mp h).2
  constructor
  · rintro ⟨Y, h⟩
    exact cop.dvd_of_dvd_mul_left ⟨Y, ((inverseThirdIff hp pair right).mp h).symm⟩
  · intro h
    exact ⟨A*X/z, (inverseThirdIff hp pair right).mpr
      (Nat.mul_div_cancel' (h.trans (Nat.dvd_mul_left X A)))⟩

/-- Moving r across the product leaves the same residual numerator z. -/
theorem moveFactor (pair : q*A = 1+p*z) (split : A = E*r) :
    q*r*E = 1+p*z := by rw [← pair, split]; ring

/-- A successful transfer gives the three explicit natural denominators. -/
theorem recover (hp : 0 < p) (pair : q*A = 1+p*z) (split : A = E*r)
    (hit : 4*z ∣ p+q*r) :
    let B := (p+q*r)/4
    Decomposition p B (p*(E*B)) (E*B/z) := by
  obtain ⟨a, ha⟩ := hit
  let B := (p+q*r)/4
  have b : B = z*a := by
    unfold B
    rw [ha, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  have right : 4*B = p+q*r := by rw [b, ha]; ring
  apply (inverseThirdIff hp (moveFactor pair split) right).mpr
  exact Nat.mul_div_cancel' (show z ∣ E*B from ⟨E*a, by rw [b]; ring⟩)

/-- On the prime branch an actual transfer meets the ordered rational target. -/
theorem orderedOfTransfer (prime : p.Prime) (res : p % 4 = 1)
    (pair : q*A = 1+p*z) (split : A = E*r) (hit : 4*z ∣ p+q*r) :
    OrderedTarget p := by
  apply (strictIffOrderedTarget prime.pos).mp
  exact ErdosStraus.Order.strictOfPrimeDivisors res
    (fun _ h => (Nat.dvd_prime prime).mp h) (recover prime.pos pair split hit)

end ErdosStraus.CrossTable
