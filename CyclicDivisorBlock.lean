import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.OrderOfElement

/-! # Enlarging the stabilizer of a divisor residue set

An actual prime with available exponent v contributes the powers from zero
through v. Once they cover a cycle modulo a previously obtained subgroup,
the prime itself stabilizes the whole set of products.
-/

namespace ErdosStraus.DivisorBlock

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G]

/-- The other factors may be any subset of the finite group. -/
def block (q : G) (v : ℕ) (rest : Set G) : Set G :=
  {x | ∃ i ≤ v, ∃ r ∈ rest, x = q^i*r}

/-- Any positive period modulo J suffices. In particular, o may be taken
to be the order of the image of q in a group quotient by J. -/
theorem enlargeStabilizer {q : G} {v o : ℕ} {rest : Set G} {J : Subgroup G}
    (stable : J ≤ MulAction.stabilizer G (block q v rest))
    (period : q^o ∈ J) (positive : 0 < o) (width : o ≤ v+1) :
    J ⊔ Subgroup.closure ({q} : Set G) ≤ MulAction.stabilizer G (block q v rest) := by
  apply sup_le stable
  apply (Subgroup.closure_le _).mpr
  apply Set.singleton_subset_iff.mpr
  apply (MulAction.mem_stabilizer_set' (block q v rest).toFinite).mpr
  rintro x ⟨i, hi, r, hr, rfl⟩
  change q*(q^i*r) ∈ block q v rest
  rw [← mul_assoc, ← pow_succ']
  by_cases step : i+1 ≤ v
  · exact ⟨i+1, step, r, hr, rfl⟩
  · have wrap : o+(i+1-o) = i+1 := by omega
    have base : q^(i+1-o)*r ∈ block q v rest :=
      ⟨i+1-o, by omega, r, hr, rfl⟩
    have act := (MulAction.mem_stabilizer_set' (block q v rest).toFinite).mp
      (stable period) base
    change q^o*(q^(i+1-o)*r) ∈ block q v rest at act
    rwa [← mul_assoc, ← pow_add, wrap] at act

/-- The quotient order supplies the period required for a normal subgroup. -/
theorem enlargeByQuotientOrder {q : G} {v : ℕ} {rest : Set G} {J : Subgroup G} [J.Normal]
    (stable : J ≤ MulAction.stabilizer G (block q v rest))
    (width : orderOf (q : G ⧸ J) ≤ v+1) :
    J ⊔ Subgroup.closure ({q} : Set G) ≤ MulAction.stabilizer G (block q v rest) := by
  apply enlargeStabilizer stable _ (orderOf_pos (q : G ⧸ J)) width
  exact (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow, pow_orderOf_eq_one])

/-- When the shared target set contains the identity, each element of the
enlarged subgroup is represented by an actual bounded exponent and rest. -/
theorem targetRepresented {q t : G} {v o : ℕ} {rest : Set G} {J : Subgroup G}
    (stable : J ≤ MulAction.stabilizer G (block q v rest))
    (period : q^o ∈ J) (positive : 0 < o) (width : o ≤ v+1)
    (one : (1 : G) ∈ block q v rest) (target : t ∈ J ⊔ Subgroup.closure ({q} : Set G)) :
    ∃ i ≤ v, ∃ r ∈ rest, t = q^i*r := by
  have act := (MulAction.mem_stabilizer_set' (block q v rest).toFinite).mp
    (enlargeStabilizer stable period positive width target) one
  change t ∈ block q v rest
  simpa only [smul_eq_mul, mul_one] using act

end ErdosStraus.DivisorBlock
