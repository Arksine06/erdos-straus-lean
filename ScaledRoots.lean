import DualTable
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Distinct translates of a quadratic root set

Reduction to a divisor of the modulus distinguishes multipliers up to sign.
The counting argument does not require the divisor to be prime once the
two possible signs have been established.
-/

namespace ErdosStraus.ScaledRoots

variable {t m s a b p h A B u v : ℕ}

/-- The reduction of a root has one of two possible signs. -/
def Signed (sub : m ∣ t) (z : ZMod t) : Prop :=
  ZMod.castHom sub (ZMod m) z = 1 ∨ ZMod.castHom sub (ZMod m) z = -1

/-- A collision forces the two multipliers to agree up to sign modulo m,
with no restriction on their size. -/
theorem multiplierSign {sub : m ∣ t} {z w : ZMod t} (hz : Signed sub z) (hw : Signed sub w)
    (same : (a : ZMod t)*z = (b : ZMod t)*w) :
    (a : ZMod m) = b ∨ (a : ZMod m) = -b := by
  have reduced := congrArg (ZMod.castHom sub (ZMod m)) same
  rw [map_mul, map_mul, map_natCast, map_natCast] at reduced
  rcases hz with h₁ | h₁ <;> rcases hw with h₂ | h₂ <;>
    simp only [h₁, h₂, mul_one, mul_neg, neg_inj] at reduced
  · exact Or.inl reduced
  · exact Or.inr reduced
  · exact Or.inr (neg_eq_iff_eq_neg.mp reduced)
  · exact Or.inl reduced

private theorem smallSignEq (ha : 0 < a) (hb : 0 < b) (sa : 2*a < m) (sb : 2*b < m)
    (same : (a : ZMod m) = b ∨ (a : ZMod m) = -b) : a = b := by
  have direct (e : (a : ZMod m) = b) : a = b := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : a < m),
      Nat.mod_eq_of_lt (by omega : b < m)] at e
    exact e
  have impossible (e : (a : ZMod m) = -b) : False := by
    have zero : ((a+b : ℕ) : ZMod m) = 0 := by rw [Nat.cast_add, e, neg_add_cancel]
    have := Nat.le_of_dvd (by omega : 0 < a+b) ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    omega
  exact same.elim direct (fun e => (impossible e).elim)

/-- A collision between two translates determines the small multiplier. -/
theorem multiplierEq {sub : m ∣ t} {z w : ZMod t} (hz : Signed sub z) (hw : Signed sub w)
    (ha : 0 < a) (hb : 0 < b) (sa : 2*a < m) (sb : 2*b < m)
    (same : (a : ZMod t)*z = (b : ZMod t)*w) : a = b :=
  smallSignEq ha hb sa sb (multiplierSign hz hw same)

/-- A unit multiplier preserves every distinction between roots modulo t. -/
theorem scaleInjective (unit : B.Coprime t) :
    Function.Injective (fun z : ZMod t => (B : ZMod t)*z) := by
  intro z w e
  apply (ZMod.unitOfCoprime B unit).mul_right_inj.mp
  rwa [ZMod.coe_unitOfCoprime]

/-- A translate of a finite set of roots. -/
def scale (B : ℕ) (Z : Finset (ZMod t)) : Finset (ZMod t) :=
  Z.image fun z => (B : ZMod t)*z

/-- All the translates indexed by small positive multipliers are disjoint. -/
theorem disjointScales {sub : m ∣ t} (Z : Finset (ZMod t))
    (signs : ∀ z ∈ Z, Signed sub z) (ha : 0 < a) (hb : 0 < b)
    (sa : 2*a < m) (sb : 2*b < m) (diff : a ≠ b) :
    Disjoint (scale a Z) (scale b Z) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨z, hz, eqz⟩ := Finset.mem_image.mp hx
  obtain ⟨w, hw, eqw⟩ := Finset.mem_image.mp hy
  exact diff (multiplierEq (signs z hz) (signs w hw) ha hb sa sb (eqz.trans eqw.symm))

/-- The count applies to arbitrarily large multipliers whenever their
residues modulo m are pairwise distinct up to sign. -/
theorem cardScalesOfSeparated {sub : m ∣ t} (D : Finset ℕ) (Z : Finset (ZMod t))
    (signs : ∀ z ∈ Z, Signed sub z)
    (units : ∀ B ∈ D, B.Coprime t)
    (separated : ∀ i ∈ D, ∀ j ∈ D, ((i : ZMod m) = j ∨ (i : ZMod m) = -j) → i = j) :
    (D.biUnion fun B => scale B Z).card = D.card * Z.card := by
  have pairwise : (D : Set ℕ).PairwiseDisjoint (fun B => scale B Z) := by
    intro i hi j hj diff
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z, hz, eqz⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, eqw⟩ := Finset.mem_image.mp hy
    exact diff (separated i hi j hj
      (multiplierSign (signs z hz) (signs w hw) (eqz.trans eqw.symm)))
  rw [Finset.card_biUnion pairwise]
  calc
    _ = ∑ _i ∈ D, Z.card := Finset.sum_congr rfl fun B hB =>
      Finset.card_image_of_injective _ (scaleInjective (units B hB))
    _ = _ := by simp

/-- Small positive multipliers are automatically separated up to sign. -/
theorem cardScales {sub : m ∣ t} (D : Finset ℕ) (Z : Finset (ZMod t))
    (signs : ∀ z ∈ Z, Signed sub z)
    (small : ∀ B ∈ D, 0 < B ∧ 2*B < m ∧ B.Coprime t) :
    (D.biUnion fun B => scale B Z).card = D.card * Z.card :=
  cardScalesOfSeparated D Z signs (fun B hB => (small B hB).2.2)
    (fun i hi j hj => smallSignEq (small i hi).1 (small j hj).1
      (small i hi).2.1 (small j hj).2.1)

/-- A quadratic root on the full modulus. -/
def Root (h r : ℕ) (z : ZMod t) : Prop :=
  ((4*h*r^2 : ℕ) : ZMod t)*z^2 + 1 = 0

private theorem signedSquare {m : ℕ} (prime : m.Prime) {c x y : ZMod m}
    (known : c*y^2 + 1 = 0) : c*x^2 + 1 = 0 ↔ x = y ∨ x = -y := by
  let _ : Fact m.Prime := ⟨prime⟩
  have nonzero : c ≠ 0 := by
    intro zero
    simp [zero] at known
  rw [← eq_neg_iff_add_eq_zero, ← (eq_neg_iff_add_eq_zero.mpr known),
    mul_right_inj' nonzero, sq_eq_sq_iff_eq_or_eq_neg]

/-- The known root 1 modulo a prime forces the two signs for every root. -/
theorem rootSigned {r : ℕ} {z : ZMod t} (sub : m ∣ t) (prime : m.Prime)
    (base : m ∣ 4*h*r^2+1) (root : Root h r z) : Signed sub z := by
  have known : ((4*h*r^2 : ℕ) : ZMod m)*(1 : ZMod m)^2 + 1 = 0 := by
    rw [one_pow, mul_one, ← Nat.cast_one, ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr base
  apply (signedSquare prime known).mp
  unfold Root at root
  have lower := congrArg (ZMod.castHom sub (ZMod m)) root
  rwa [map_add, map_mul, map_natCast, map_pow, map_one, map_zero] at lower

/-- For a small unit q, all its divisors may be used as multipliers.
The separate divisor and root counts are explicit hypotheses. -/
theorem cardDivisorScales {q r J k : ℕ} (sub : m ∣ t) (prime : m.Prime)
    (base : m ∣ 4*h*r^2+1) (positive : 0 < q) (small : 2*q < m) (unit : q.Coprime t)
    (Z : Finset (ZMod t)) (roots : ∀ z ∈ Z, Root h r z)
    (divisorCount : q.divisors.card = 2^J) (rootCount : Z.card = 2^k) :
    (q.divisors.biUnion fun B => scale B Z).card = 2^(J+k) := by
  have good : ∀ B ∈ q.divisors, 0 < B ∧ 2*B < m ∧ B.Coprime t := by
    intro B hB
    have factor := (Nat.mem_divisors.mp hB).1
    have := Nat.le_of_dvd positive factor
    exact ⟨Nat.pos_of_dvd_of_pos factor positive, by omega, unit.of_dvd_left factor⟩
  rw [cardScales _ _ (fun z hz => rootSigned sub prime base (roots z hz)) good,
    divisorCount, rootCount, pow_add]

/-- The quadratic criterion after assigning A and B to opposite sides. -/
theorem splitIffQuadratic (table : 4*(h*(A*B)*(u*v)) = 1+p*t) :
    t ∣ A*u+B*v ↔ t ∣ 4*h*A^2*u^2+1 := by
  have tab : 4*(h*(A*u)*(B*v)) = 1^2+p*t := by rw [one_pow, ← table]; ring
  have iff := DualTable.rootIffSum (by simp : t.Coprime 1) tab
  rw [one_pow, show 4*h*(A*u)^2 = 4*h*A^2*u^2 by ring] at iff
  exact iff.symm

/-- The split test is equivalent to membership in B times the common
root set. Invertibility of B follows from the table itself. -/
theorem splitIffScale (table : 4*(h*(A*B)*(u*v)) = 1+p*t) :
    t ∣ A*u+B*v ↔ ∃ z : ZMod t, Root h (A*B) z ∧ (B : ZMod t)*z = u := by
  have tab : 4*(h*(A*B)*(u*v)) = 1^2+p*t := by rwa [one_pow]
  have cop := (DualTable.tableUnit (by simp : t.Coprime 1) tab).of_dvd_right
    (show B ∣ 4*(h*(A*B)*(u*v)) from ⟨4*h*A*u*v, by ring⟩)
  have convertRoot {z : ZMod t} (eqn : (B : ZMod t)*z = u) :
      Root h (A*B) z ↔ t ∣ 4*h*A^2*u^2+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold Root
    push_cast
    rw [← eqn]
    ring_nf
  rw [splitIffQuadratic table]
  constructor
  · intro hit
    let e := ZMod.unitOfCoprime B cop.symm
    have eqn : (B : ZMod t)*((e⁻¹ : (ZMod t)ˣ) : ZMod t)*u = u := by
      rw [← ZMod.coe_unitOfCoprime B cop.symm, Units.mul_inv, one_mul]
    rw [mul_assoc] at eqn
    exact ⟨_, (convertRoot eqn).mpr hit, eqn⟩
  · rintro ⟨z, root, eqn⟩
    exact (convertRoot eqn).mp root

/-- For a coprime split of the modulus, the signs at m and the quadratic
test at s are jointly necessary and sufficient. -/
theorem splitIffLocal (prime : m.Prime) (cop : m.Coprime s)
    (base : m ∣ 4*h*(A*B)^2+1) (table : 4*(h*(A*B)*(u*v)) = 1+p*(m*s)) :
    m*s ∣ A*u+B*v ↔
      ((u : ZMod m) = B ∨ (u : ZMod m) = -B) ∧ s ∣ 4*h*A^2*u^2+1 := by
  have known : ((4*h*A^2 : ℕ) : ZMod m)*(B : ZMod m)^2 + 1 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add,
      ZMod.natCast_eq_zero_iff, show 4*h*A^2*B^2 = 4*h*(A*B)^2 by ring]
    exact base
  have localTest : m ∣ 4*h*A^2*u^2+1 ↔ (u : ZMod m) = B ∨ (u : ZMod m) = -B := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_pow]
    exact signedSquare prime known
  rw [splitIffQuadratic table, ← localTest]
  exact ⟨fun e => ⟨(Nat.dvd_mul_right m s).trans e, (Nat.dvd_mul_left s m).trans e⟩,
    fun e => cop.mul_dvd_of_dvd_of_dvd e.1 e.2⟩

end ErdosStraus.ScaledRoots
