import Arrival
import DualTable
import Mathlib.Data.Int.ModEq

/-! # Transferring a primitive binary representation through a ternary identity

The coordinates and Gram entries may have either sign. The counting argument
for representations is external to this file. Existence of a reduced root is
proved here, while an exact divisor hit is an explicit additional hypothesis.
-/

namespace ErdosStraus.TernaryArrival
open ErdosStraus.Arrival ErdosStraus.Upstream

variable {A L E X Y X' Y' b e : ℤ} {p t c m r V B U D Z : ℕ}

def form (A L E X Y : ℤ) : ℤ := A*X^2 + 2*L*X*Y + E*Y^2

def pairing (A L E X Y X' Y' : ℤ) : ℤ :=
  A*X*X' + L*(X*Y'+X'*Y) + E*Y*Y'

theorem gramIdentity (det : A*E-L^2 = (c : ℤ)) (basis : X*Y'-X'*Y = 1) :
    form A L E X Y * form A L E X' Y' =
      pairing A L E X Y X' Y' ^ 2 + c := by
  calc
    _ = pairing A L E X Y X' Y' ^ 2 + (A*E-L^2)*(X*Y'-X'*Y)^2 := by
      unfold pairing form
      ring
    _ = _ := by rw [det, basis]; ring

/-- Complete the primitive first column using integral Bézout coefficients. -/
theorem gramWitness (det : A*E-L^2 = (c : ℤ))
    (prim : X.gcd Y = 1) (repr : form A L E X Y = t) :
    ∃ b e : ℤ, (t : ℤ)*e = b^2+c := by
  have basis : X*X.gcdA Y - (-X.gcdB Y)*Y = 1 := by
    calc
      _ = (X.gcd Y : ℤ) := by rw [Int.gcd_eq_gcd_ab]; ring
      _ = 1 := by rw [prim]; rfl
  exact ⟨_, _, repr ▸ gramIdentity det basis⟩

/-- Square a congruence and cancel the coefficient coprime to the shift. -/
theorem rootOfGram (gram : (t : ℤ)*e = b^2+c) (unit : c.Coprime t)
    (line : 2*(c : ℤ)*m*r ≡ b [ZMOD t]) : t ∣ 4*c*(m*r)^2+1 := by
  apply unit.symm.dvd_of_dvd_mul_left
  apply Int.natCast_dvd_natCast.mp
  push_cast
  apply Int.modEq_zero_iff_dvd.mp
  calc
    _ = (2*(c : ℤ)*m*r)^2+c := by ring
    _ ≡ b^2+c [ZMOD t] := (line.pow 2).add_right _
    _ ≡ 0 [ZMOD t] := by rw [← gram]; exact (dvd_mul_right _ _).modEq_zero_int

/-- The least nonnegative representative is positive when the shift exceeds one. -/
theorem reducedRoot (gram : (t : ℤ)*e = b^2+c) (ht : 1 < t)
    (unit : (2*c*m).Coprime t) :
    ∃ r : ℕ, 0 < r ∧ r < t ∧ 2*(c : ℤ)*m*r ≡ b [ZMOD t] ∧
      t ∣ 4*c*(m*r)^2+1 := by
  obtain ⟨z, hz⟩ := Int.mod_coprime unit
  push_cast at hz
  obtain ⟨r, hlt, hr⟩ := Int.existsUnique_equiv_nat (z*b) (show (0 : ℤ) < t by omega)
  have line : 2*(c : ℤ)*m*r ≡ b [ZMOD t] := by
    calc
      _ ≡ 2*(c : ℤ)*m*(z*b) [ZMOD t] := hr.mul_left _
      _ = 2*(c : ℤ)*m*z*b := by ring
      _ ≡ 1*b [ZMOD t] := hz.mul_right _
      _ = b := one_mul _
  have uc : c.Coprime t := Nat.Coprime.of_dvd_left
    (show c ∣ 2*c*m from ⟨2*m, by ring⟩) unit
  have root := rootOfGram gram uc line
  have hrp : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro he
    have one : t ∣ 1 := by simpa [he] using root
    have := Nat.eq_one_of_dvd_one one
    omega
  exact ⟨r, hrp, by omega, line, root⟩

/-- Each of the two factors can be used in the modular equation. -/
theorem splitShift (bound : D*Z ≤ U)
    (eqn : p + (t + 4*c*B*D^2*Z^2) = 4*c*B*U^2) :
    p+t = 4*c*B*(U-D*Z)*(U+D*Z) := by
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le bound
  rw [hw] at eqn ⊢
  rw [Nat.add_sub_cancel_left]
  apply Nat.add_right_cancel (m := 4*c*B*D^2*Z^2)
  rw [Nat.add_assoc, eqn]
  ring

/-- A hit in the selected direction gives the strictly ordered target. -/
theorem orderedOfGramHit (hp : p.Prime) (res : p % 4 = 1)
    (ht : 0 < t) (hc : 0 < c) (hm : 0 < m) (hr : 0 < r)
    (gram : (t : ℤ)*e = b^2+c) (unit : c.Coprime t)
    (line : 2*(c : ℤ)*m*r ≡ b [ZMOD t])
    (shift : p+t = 4*c*m*V) (hit : r ∣ V) : OrderedTarget p := by
  obtain ⟨K, hK⟩ := hit
  have eqn : p+t = 4*c*(m*r)*K := by rw [shift, hK]; ring
  obtain ⟨_, _, _, _, _, row⟩ := rowOfRoot hp.pos ht hc (Nat.mul_pos hm hr)
    (rootOfGram gram unit line) eqn
  exact row.ordered hp res

/-- Given a primitive representation and one direction of the split, produce
a genuine smaller row and isolate the remaining divisor condition. -/
theorem smallerOfPrimitive (hp : p.Prime) (res : p % 4 = 1)
    (ht : 1 < t) (hc : 0 < c) (hm : t < m) (hV : 2*t < V)
    (det : A*E-L^2 = (c : ℤ)) (prim : X.gcd Y = 1)
    (repr : form A L E X Y = t) (shift : p+t = 4*c*m*V) :
    ∃ r q d s : ℕ, 0 < r ∧ r < t ∧ 1 < q ∧ 2*q < p ∧
      q+t = 4*c*m*r ∧ SourceLift.Row q c (m*r) d 1 s 1 ∧
      (r ∣ V → OrderedTarget p) := by
  have hm' : 0 < m := by omega
  have scale : 0 < 4*c*m := by positivity
  have lt : t < p := by
    have := Nat.le_mul_of_pos_left V scale
    omega
  have pt : p.Coprime t := hp.coprime_iff_not_dvd.mpr fun h =>
    lt.not_ge (Nat.le_of_dvd (by omega) h)
  have whole : (4*c*m*V).Coprime t := by
    rw [← shift]
    exact (Nat.coprime_add_self_right.mpr pt.symm).symm
  have unit : (2*c*m).Coprime t :=
    Nat.Coprime.of_dvd_left (show 2*c*m ∣ 4*c*m*V from ⟨2*V, by ring⟩) whole
  obtain ⟨b, e, gram⟩ := gramWitness det prim repr
  obtain ⟨r, hr, hrt, line, root⟩ := reducedRoot gram ht unit
  have lower : t+1 < 4*c*m*r := by
    have h₁ : m ≤ c*m := Nat.le_mul_of_pos_left _ hc
    have h₂ : 4*c*m ≤ 4*c*m*r := Nat.le_mul_of_pos_right _ hr
    rw [Nat.mul_assoc 4 c m] at h₂ ⊢
    omega
  obtain ⟨q, heq⟩ := Nat.exists_eq_add_of_le (show t ≤ 4*c*m*r by omega)
  have src : q+t = 4*c*(m*r)*1 := by rw [mul_one, ← mul_assoc]; omega
  have lo : 1 < q := by omega
  have hi : 2*q < p := by
    have hs : 2*(4*c*m*r) < 4*c*m*V := by
      rw [show 2*(4*c*m*r) = 4*c*m*(2*r) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) scale
    omega
  obtain ⟨s, d, _, _, _, row⟩ := rowOfRoot (show 0 < q by omega) (by omega)
    hc (Nat.mul_pos hm' hr) root src
  have uc : c.Coprime t :=
    Nat.Coprime.of_dvd_left (show c ∣ 2*c*m from ⟨2*m, by ring⟩) unit
  exact ⟨r, q, d, s, hr, hrt, lo, hi, by omega, row,
    orderedOfGramHit hp res (by omega) hc hm' hr gram uc line shift⟩

/-- Two congruent representatives may share the square of the remaining factor. -/
theorem orderedOfPairedRoots {u v : ℕ} (hp : p.Prime) (res : p % 4 = 1)
    (ht : 0 < t) (small : t < p) (shift : p+t = 4*c*m*V)
    (root : t ∣ 4*c*m^2*u^2+1) (same : u ≡ v [MOD t])
    (hit : u*v ∣ c*V^2) : OrderedTarget p := by
  let x := c*m*V
  let z := c*m^2*(u*v)
  have step : p+t = 4*x := by rw [shift]; unfold x; ring
  have hx : 0 < x := by omega
  have hroot : t ∣ 4*z+1 := by
    have h : 4*c*m^2*u^2+1 ≡ 4*z+1 [MOD t] := by
      unfold z
      rw [pow_two u, show 4*(c*m^2*(u*v)) = 4*c*m^2*(u*v) by ring]
      exact ((same.mul_left u).mul_left _).add_right _
    exact Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr root))
  have unit : t.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun h => small.not_ge (Nat.le_of_dvd ht h)).symm
  have table : 4*(p*x) = p^2+p*t := by
    rw [show 4*(p*x) = p*(4*x) by ring, ← step]; ring
  have factor : p^2*z ∣ (p*x)^2 := by
    obtain ⟨k, hk⟩ := hit
    refine ⟨k, ?_⟩
    calc
      _ = p^2*(c*m^2)*(c*V^2) := by unfold x; ring
      _ = _ := by rw [hk]; unfold z; ring
  have ok : t ∣ 4*(p^2*z)+p^2 := by
    rw [show 4*(p^2*z)+p^2 = p^2*(4*z+1) by ring]
    exact dvd_mul_of_dvd_right hroot _
  have sol := DualTable.squareDivisorRecover hp.pos (Nat.mul_pos hp.pos hx)
    unit table (show p^2 ∣ p*(p*x) from ⟨x, by ring⟩) factor ok
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res hp.eq_one_or_self_of_dvd sol)

end ErdosStraus.TernaryArrival
