import UniversalGlue

/-! # Reconstructing denominators from a pointwise divisibility certificate -/

namespace ErdosStraus.Gluing
open ErdosStraus.Universal

/-- A positive factorization of the box equation, together with one exact
sum, suffices to construct three positive denominators for the given input. -/
theorem reconstruct {p s k b j a : Nat}
    (hp : 0 < p) (hk : 0 < k) (hb : 0 < b) (hj : 0 < j) (ha : 0 < a)
    (box : 4 * k * b * j = p * s + 1) (arms : a * s = b + j) :
    Decomposition p (p * (k * b * j)) (k * a * b) (k * a * j) := by
  let K := k * b * j
  let X := k * a * b
  let Y := k * a * j
  have hK : 4 * K = p * s + 1 := by
    change 4 * (k * b * j) = p * s + 1
    simpa only [Nat.mul_assoc] using box
  have hsum : s * (X * Y) = K * (X + Y) := by
    change s * ((k * a * b) * (k * a * j)) = (k * b * j) * (k * a * b + k * a * j)
    calc
      _ = (k * b * j) * ((k * a) * (a * s)) := by ac_rfl
      _ = (k * b * j) * ((k * a) * (b + j)) := by rw [arms]
      _ = _ := by rw [Nat.mul_add]
  refine ⟨Nat.mul_pos hp (Nat.mul_pos (Nat.mul_pos hk hb) hj),
    Nat.mul_pos (Nat.mul_pos hk ha) hb, Nat.mul_pos (Nat.mul_pos hk ha) hj, ?_⟩
  change 4 * (p * K) * X * Y = p * ((p * K) * X + (p * K) * Y + X * Y)
  calc
    _ = p * ((4 * K) * (X * Y)) := by ac_rfl
    _ = p * ((p * s + 1) * (X * Y)) := by rw [hK]
    _ = p * (p * (s * (X * Y)) + X * Y) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    _ = p * (p * (K * (X + Y)) + X * Y) := by rw [hsum]
    _ = _ := by simp only [Nat.mul_add]; ac_rfl

/-- The only extra input needed here is an actual divisibility witness at
the same point. Positivity of its quotient follows from the two arms. -/
theorem fromDivisibleArms {p s k b j : Nat}
    (hp : 0 < p) (hk : 0 < k) (hb : 0 < b) (hj : 0 < j)
    (box : 4 * k * b * j = p * s + 1) (hit : s ∣ b + j) :
    ∃ x y z, Decomposition p x y z := by
  obtain ⟨a, h⟩ := hit
  cases a with
  | zero => simp_all
  | succ t =>
    have ha : (t + 1) * s = b + j := by simpa [Nat.mul_comm] using h.symm
    exact ⟨_, _, _, reconstruct hp hk hb hj (Nat.zero_lt_succ t) box ha⟩

end ErdosStraus.Gluing
