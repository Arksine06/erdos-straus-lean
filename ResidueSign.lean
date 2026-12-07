import Mathlib.Algebra.Group.Hom.Basic

/-! # Test multiplicativity on products in one fixed residue class

If every pair and every triple with product t has the same product of
labels, the given labels form a character when the codomain is a sign group.
The argument works for arbitrary groups, without a commutativity assumption.
-/

namespace ErdosStraus.Residue

/-- A known defect produces two factorizations of any prescribed target
with different label products. They share the same explicit last factor. -/
theorem correctedCollision {G A : Type*} [Group G] [Group A] (f : G → A)
    (x y t : G) (defect : f (x*y) ≠ f x*f y) :
    ∃ z, (x*y)*z = t ∧ f (x*y)*f z ≠ f x*f y*f z := by
  exact ⟨(x*y)⁻¹*t, mul_inv_cancel_left _ _, fun h => defect (mul_right_cancel h)⟩

/-- The two tables on one target fiber characterize a homomorphism. -/
theorem targetTablesIffHom {G A : Type*} [Group G] [Group A]
    (f : G → A) (t : G) (s : A) :
    ((∀ x y, x*y = t → f x*f y = s) ∧
      (∀ x y z, x*y*z = t → f x*f y*f z = s)) ↔
    ∃ φ : G →* A, (∀ x, f x = φ x) ∧ φ t = s := by
  constructor
  · rintro ⟨pairs, triples⟩
    have mult (x y : G) : f (x*y) = f x*f y := by
      let z := (x*y)⁻¹*t
      have hits : (x*y)*z = t := mul_inv_cancel_left _ _
      exact mul_right_cancel ((pairs (x*y) z hits).trans (triples x y z hits).symm)
    have unit : f 1 = 1 := by
      apply mul_right_cancel (b := f 1)
      rw [one_mul, ← mult, one_mul]
    let φ : G →* A := ⟨⟨f, unit⟩, mult⟩
    refine ⟨φ, fun _ => rfl, ?_⟩
    simpa [φ, unit] using pairs 1 t (one_mul t)
  · rintro ⟨φ, labels, target⟩
    constructor
    · intro x y h
      rw [labels, labels, ← map_mul, h, target]
    · intro x y z h
      rw [labels, labels, labels, ← map_mul, ← map_mul, h, target]

end ErdosStraus.Residue
