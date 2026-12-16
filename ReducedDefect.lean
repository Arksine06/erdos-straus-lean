import ContinuantTransfer
import Mathlib.Data.Nat.ModEq

/-!
# Divisibility at a lifted endpoint

The reconstruction works for every positive modulus and endpoint.
No sign assumption, primality condition on the modulus, or upper
bound on the representative is needed.
-/

namespace ErdosStraus.ReducedDefect

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p q z Z l : ℕ}

private theorem low (hp : 0 < p) (_hq : 0 < q) (hz : 0 < Z) (_hl : 0 < l)
    (eq : q + 1 = 4 * Z) (hit : q ∣ p * (4 * l) + 1) (square : l ∣ Z ^ 2) :
    ∃ H Y : ℕ, Decomposition p H (p * Z) (p * Y) := by
  have div : q ∣ Z + p * l := by
    have four : q ∣ 4 * (Z + p * l) := by
      rw [show 4 * (Z + p * l) = q + (p * (4 * l) + 1) by
        rw [mul_add, ← eq]; ring]
      exact dvd_add (dvd_refl q) hit
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right q (Z + p * l))).mpr
    rw [← add_one_mul, eq, mul_comm 4, mul_assoc]
    exact dvd_mul_of_dvd_right four _
  obtain ⟨Y, hy⟩ := div
  have hY : 0 < Y := Nat.pos_of_mul_pos_left (by omega : 0 < q * Y)
  have box : 4 * Z * Y = Y + Z + p * l := by rw [← eq, add_mul, one_mul, ← hy]; omega
  have hd : l ∣ Z * Y := by
    have rhs : l ∣ Z * (Z + p * l) := by
      rw [mul_add, ← pow_two]
      exact dvd_add square (dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _)
    apply (Nat.dvd_add_iff_left rhs).mpr
    rw [show Z * Y + Z * (Z + p * l) = Z ^ 2 * (4 * Y) by
      rw [← mul_add, ← add_assoc, ← box]; ring ]
    exact dvd_mul_of_dvd_left square _
  obtain ⟨H, hh⟩ := hd
  have hH : 0 < H := Nat.pos_of_mul_pos_left (by rw [← hh]; positivity : 0 < l * H)
  refine ⟨H, Y, hH, by positivity, by positivity, ?_⟩
  calc
    _ = p ^ 2 * H * (4 * Z * Y) := by ring
    _ = p ^ 2 * H * (Y + Z) + p ^ 3 * (l * H) := by rw [box]; ring
    _ = _ := by rw [← hh]; ring

/-- A positive endpoint in either orientation gives three denominators.
The marked denominator is retained, even above the input prime. -/
theorem denominators (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) (four : 4 ∣ z)
    (hit : q ∣ p + z ∨ q ∣ p * z + 1) (square : 4 * z ∣ (q + 1) ^ 2) :
    ∃ H Z Y : ℕ, q + 1 = 4 * Z ∧ Decomposition p H (p * Z) (p * Y) := by
  obtain ⟨l, rfl⟩ := four
  have hl : 0 < l := by omega
  have div : 4 ∣ q + 1 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact dvd_trans (show 4 ^ 2 ∣ 4 * (4 * l) from ⟨l, by ring⟩) square
  obtain ⟨Z, eq⟩ := div
  have hZ : 0 < Z := by omega
  have sq : l ∣ Z ^ 2 := by
    rw [eq, mul_pow, ← mul_assoc, ← pow_two] at square
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4 ^ 2) square
  rcases hit with high | lowHit
  · obtain ⟨v, hv⟩ := sq
    have pos : 0 < v := Nat.pos_of_mul_pos_left (by rw [← hv]; positivity : 0 < l * v)
    have twin : q ∣ p * (4 * v) + 1 := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right q (q + 2))).mpr
      rw [show q * (q + 2) + (p * (4 * v) + 1) = (p + 4 * l) * (4 * v) by
        calc
          _ = (q + 1) ^ 2 + p * (4 * v) := by ring
          _ = _ := by rw [eq, mul_pow, hv]; ring]
      exact dvd_mul_of_dvd_left high _
    obtain ⟨H, Y, dec⟩ := low hp hq hZ pos eq twin ⟨l, by rw [hv, mul_comm]⟩
    exact ⟨H, Z, Y, eq, dec⟩
  · obtain ⟨H, Y, dec⟩ := low hp hq hZ hl eq lowHit sq
    exact ⟨H, Z, Y, eq, dec⟩

theorem ordered (hp : p.Prime) (hr : p % 4 = 1) (hq : 0 < q) (hz : 0 < z)
    (four : 4 ∣ z) (hit : q ∣ p + z ∨ q ∣ p * z + 1)
    (square : 4 * z ∣ (q + 1) ^ 2) : OrderedTarget p := by
  obtain ⟨_, _, _, _, dec⟩ := denominators hp.pos hq hz four hit square
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors hr hp.eq_one_or_self_of_dvd dec)

/-- A row at a lifted endpoint z. For z = 4 c a² one can always set
M = 4 c a. Neither the sign of q nor the size of z relative to q is fixed. -/
structure Lift (p q z M : ℕ) where
  N : ℕ
  R : ℕ
  qpos : 0 < q
  zpos : 0 < z
  four : 4 ∣ z
  support : 4 * z ∣ M ^ 2
  face : p + z = q * N ∨ p * z + 1 = q * N
  rpos : 0 < R
  rlt : R < M
  rem : M ∣ q * R + 1

variable {M d b : ℕ}

/-- Compress the usual inverse defect by reducing it modulo M. -/
theorem liftOfDefect {N B : ℕ} (hq : 0 < q) (hz : 0 < z)
    (four : 4 ∣ z) (small : 1 < M) (div : M ∣ z) (support : 4 * z ∣ M ^ 2)
    (face : p + z = q * N ∨ p * z + 1 = q * N) (defect : z ∣ q * B + 1) :
    ∃ t : Lift p q z M, t.N = N ∧ t.R = B % M := by
  have eq : q * (B % M) + 1 ≡ q * B + 1 [MOD M] :=
    ((Nat.mod_modEq B M).mul_left q).add_right 1
  have step := Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (div.trans defect)))
  have pos : 0 < B % M := by
    by_contra! bad
    rw [show B % M = 0 by omega, mul_zero, zero_add] at step
    have := Nat.dvd_one.mp step
    omega
  exact ⟨⟨N, _, hq, hz, four, support, face, pos, Nat.mod_lt _ (by omega), step⟩, rfl, rfl⟩

namespace Lift

variable (t : Lift p q z M)

/-- Either table can be used. The new reduced defect b is specified by
d b = R modulo M. No assumption on the sign of d is needed. -/
theorem move (hd : 0 < d) (hit : d ∣ t.N) (bp : 0 < b) (bl : b < M)
    (step : d * b ≡ t.R [MOD M]) :
    ∃ v : Lift p (q * d) z M, v.R = b ∧ t.N = d * v.N := by
  obtain ⟨n, hn⟩ := hit
  have side := t.face
  rw [hn, ← mul_assoc] at side
  have rem : M ∣ q * d * b + 1 := by
    rw [mul_assoc]
    exact Nat.modEq_zero_iff_dvd.mp (((step.mul_left q).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr t.rem))
  exact ⟨⟨n, b, Nat.mul_pos t.qpos hd, t.zpos, t.four, t.support, side, bp, bl, rem⟩, rfl, hn⟩

/-- Reducing the defect to one yields the required three denominators. -/
theorem finish (hp : p.Prime) (hr : p % 4 = 1) (done : t.R = 1) :
    OrderedTarget p := by
  have rem := t.rem
  rw [done, mul_one] at rem
  apply ordered hp hr t.qpos t.zpos t.four _ (t.support.trans (pow_dvd_pow_of_dvd rem 2))
  rcases t.face with h | h
  · exact Or.inl ⟨t.N, h⟩
  · exact Or.inr ⟨t.N, h⟩

theorem ofFactor (hp : p.Prime) (hr : p % 4 = 1) (hd : 0 < d)
    (hit : d ∣ t.N) (matchR : d ≡ t.R [MOD M]) : OrderedTarget p := by
  have lt : 1 < M := by have := t.rpos; have := t.rlt; omega
  obtain ⟨v, done, _⟩ := t.move hd hit (by decide : 0 < 1) lt (by rwa [mul_one])
  exact v.finish hp hr done

/-- A nontrivial common factor of the *reduced* defect and the quotient
gives an unconditional strict descent, preserving the selected endpoint. -/
theorem common (big : 1 < d) (div : d ∣ t.R) (hit : d ∣ t.N) :
    ∃ v : Lift p (q * d) z M, t.R = d * v.R ∧ t.N = d * v.N ∧ v.R < t.R := by
  obtain ⟨b, eq⟩ := div
  have pos : 0 < b := Nat.pos_of_mul_pos_left (by rw [← eq]; exact t.rpos : 0 < d * b)
  have lt : b < t.R := by
    have := Nat.mul_lt_mul_of_pos_right big pos
    rwa [one_mul, ← eq] at this
  obtain ⟨v, r, n⟩ := t.move (by omega : 0 < d) hit pos (lt.trans t.rlt) (by rw [eq])
  exact ⟨v, by rw [r, ← eq], n, by rwa [r]⟩

end Lift

end ErdosStraus.ReducedDefect
