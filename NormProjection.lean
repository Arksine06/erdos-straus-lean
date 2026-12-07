import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Addressing a divisor of a prescribed integer modulo a base modulus

A reserve P supplies actual divisors representing every unit class. It can
correct a specified divisor q from R together with a specified part l of L.
The remaining test is divisibility of one explicit quotient.
-/

namespace ErdosStraus.Projection

def CoversUnits (P B : ℕ) : Prop :=
  ∀ u : (ZMod B)ˣ, ∃ s : ℕ, s ∣ P ∧ (s : ZMod B) = (u : ZMod B)

/-- The factors all divide their own inputs. One copy of P*L already
suffices for the resulting product to divide the larger integer. -/
theorem projectActualDivisor {P B L R q l : ℕ} (hP : 0 < P)
    (cover : CoversUnits P B) (hq : q ∣ R) (hl : l ∣ L)
    (unit : (q*l).Coprime B) (target : (ZMod B)ˣ) :
    ∃ s : ℕ, 0 < s ∧ s ∣ P ∧ q*l*s ∣ P*L*R ∧
      ((q*l*s : ℕ) : ZMod B) = (target : ZMod B) := by
  let a := ZMod.unitOfCoprime (q*l) unit
  obtain ⟨s, hs, correction⟩ := cover (a⁻¹*target)
  refine ⟨s, Nat.pos_of_dvd_of_pos hs hP, hs, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hq
    obtain ⟨v, hv⟩ := hl
    obtain ⟨w, hw⟩ := hs
    exact ⟨u*v*w, by rw [hu, hv, hw]; ring⟩
  · rw [Nat.cast_mul, correction, ← ZMod.coe_unitOfCoprime (q*l) unit]
    exact congrArg Units.val (mul_inv_cancel_left a target)

/-- The norm congruence sends a target divisor to a target complement.
This needs the norm only modulo B, and needs no coprimality with R or L. -/
theorem complementAtBase {p B Q C : ℕ} (unit : p.Coprime B)
    (norm : Nat.ModEq B (Q*C) (p^2)) (hit : B ∣ Q+p) : B ∣ C+p := by
  apply unit.symm.dvd_of_dvd_mul_left
  apply Nat.modEq_zero_iff_dvd.mp
  have pair := (Nat.modEq_zero_iff_dvd.mpr hit).mul_right C
  calc
    p*(C+p) = p*C+p^2 := by ring
    _ ≡ p*C+Q*C [MOD B] := norm.symm.add_left _
    _ = (Q+p)*C := by ring
    _ ≡ 0 [MOD B] := by simpa using pair

/-- On the full integer, both complementary divisors hit the base. For each
one, extending its hit from B to B*e is exactly a divisibility of its quotient. -/
theorem projectedNormPair {P B L R q l p : ℕ} (hP : 0 < P)
    (cover : CoversUnits P B) (hq : q ∣ R) (hl : l ∣ L)
    (unit : (q*l).Coprime B) (hp : p.Coprime B)
    (norm : Nat.ModEq B ((P*L)^2*R) (p^2)) :
    ∃ s C : ℕ, 0 < s ∧ s ∣ P ∧ (P*L)^2*R = (q*l*s)*C ∧ P*L ∣ C ∧
      B ∣ q*l*s+p ∧ B ∣ C+p ∧
      (∀ e, B*e ∣ q*l*s+p ↔ e ∣ (q*l*s+p)/B) ∧
      (∀ e, B*e ∣ C+p ↔ e ∣ (C+p)/B) := by
  obtain ⟨s, positive, hs, divides, atBase⟩ :=
    projectActualDivisor hP cover hq hl unit (-(ZMod.unitOfCoprime p hp))
  obtain ⟨a, ha⟩ := divides
  let C := a*(P*L)
  have hC : (P*L)^2*R = (q*l*s)*C := by
    calc
      _ = (P*L*R)*(P*L) := by ring
      _ = _ := by rw [ha]; unfold C; ring
  have hit : B ∣ q*l*s+p := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, atBase]
    simp
  have other := complementAtBase hp (hC ▸ norm) hit
  exact ⟨s, C, positive, hs, hC, Nat.dvd_mul_left _ _, hit, other,
    fun _ => (Nat.dvd_div_iff_mul_dvd hit).symm,
    fun _ => (Nat.dvd_div_iff_mul_dvd other).symm⟩

/-- Moving an actual factor congruent to one from the complement preserves
the base hit and translates the residual quotient by exactly Q*v. -/
theorem transferBaseOne {p B Q C j v : ℕ} (hB : 0 < B) (hit : Q+p = B*j)
    (reserve : 1+B*v ∣ C) :
    ∃ C', Q*C = (Q*(1+B*v))*C' ∧ Q*(1+B*v)+p = B*(j+Q*v) ∧
      (∀ e, B*e ∣ Q*(1+B*v)+p ↔ e ∣ j+Q*v) := by
  obtain ⟨a, ha⟩ := reserve
  have shifted : Q*(1+B*v)+p = B*(j+Q*v) := by
    calc
      _ = (Q+p) + B*(Q*v) := by ring
      _ = _ := by rw [hit]; ring
  exact ⟨a, by rw [ha]; ring, shifted,
    fun _ => by rw [shifted]; exact Nat.mul_dvd_mul_iff_left hB⟩

/-- Distinct short multipliers of one actual factor give distinct residual
quotients modulo l. The base B need not be invertible modulo l. -/
theorem shortQuotientsDistinct {p B r l u v : ℕ} (unit : r.Coprime l)
    (hu : u < l) (hv : v < l) (distinct : u ≠ v)
    (hitU : B ∣ r*u+p) (hitV : B ∣ r*v+p) :
    ¬Nat.ModEq l ((r*u+p)/B) ((r*v+p)/B) := by
  intro same
  have scaled := same.mul_left B
  rw [Nat.mul_div_cancel' hitU, Nat.mul_div_cancel' hitV] at scaled
  have products := Nat.ModEq.add_right_cancel' p scaled
  have multipliers := Nat.ModEq.cancel_left_of_coprime unit.symm products
  exact distinct (multipliers.eq_of_lt_of_lt hu hv)

end ErdosStraus.Projection
