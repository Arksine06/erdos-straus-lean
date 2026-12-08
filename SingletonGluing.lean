import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import DivisorFiber

/-! # Gluing witnesses with a single copy of each available factor -/

namespace ErdosStraus.SingletonGluing

open scoped BigOperators

variable {Q I J : Type*} [Fintype Q] [Fintype I] [Fintype J]

/-- Total weight of witnesses using a specified factor. -/
def load (w : I → ℝ) (uses : I → Q → Bool) (q : Q) : ℝ :=
  ∑ i, if uses i q then w i else 0

/-- If the sum of the products of the individual loads is below the mass
of all pairs, one pair shares no factor being counted. Weights need not
be normalized, and factors and witnesses can be labeled arbitrarily. -/
theorem compatiblePair (w : I → ℝ) (v : J → ℝ)
    (left : I → Q → Bool) (right : J → Q → Bool)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (budget : (∑ q, load w left q * load v right q) < (∑ i, w i) * ∑ j, v j) :
    ∃ i j, ∀ q, left i q = true → right j q = true → False := by
  classical
  by_contra! allCollide
  have pointwise (i : I) (j : J) :
      w i * v j ≤ ∑ q, (if left i q then w i else 0) * (if right j q then v j else 0) := by
    obtain ⟨q, hl, hr⟩ := allCollide i j
    have bound := Finset.single_le_sum (f := fun k : Q =>
      (if left i k then w i else 0) * (if right j k then v j else 0))
      (fun k _ => mul_nonneg (by split <;> simp [hw]) (by split <;> simp [hv]))
      (Finset.mem_univ q)
    simpa [hl, hr] using bound
  apply (not_le_of_gt budget)
  calc
    (∑ i, w i) * ∑ j, v j = ∑ i, ∑ j, w i * v j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, ∑ q, (if left i q then w i else 0) *
        (if right j q then v j else 0) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pointwise i j
    _ = ∑ q, load w left q * load v right q := by
      symm
      simp_rw [load, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- A selected factor contributes once to the product. -/
def subproduct {M : Type*} [CommMonoid M] (f : Q → M) (select : Q → Bool) : M :=
  ∏ q, if select q then f q else 1

/-- The symmetric difference corrects the original product by the square
of the whole intersection. Different shared factors can cancel each other. -/
theorem overlapIdentity {M : Type*} [CommMonoid M] (f : Q → M) (s t : Q → Bool) :
    subproduct f (fun q => s q ^^ t q) * subproduct (fun q => f q ^ 2) (fun q => s q && t q) =
      subproduct f s * subproduct f t := by
  unfold subproduct
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  by_cases hs : s q = true <;> by_cases ht : t q = true <;> simp [hs, ht, pow_two]

/-- Removing the common factors preserves the product of the two witnesses
when the square of every common factor is trivial in the target. -/
theorem xorProduct {M : Type*} [CommMonoid M] (f : Q → M) (s t : Q → Bool)
    (shared : ∀ q, s q = true → t q = true → f q ^ 2 = 1) :
    subproduct f (fun q => s q ^^ t q) = subproduct f s * subproduct f t := by
  have common : subproduct (fun q => f q ^ 2) (fun q => s q && t q) = 1 := by
    apply Finset.prod_eq_one
    intro q _
    by_cases hs : s q = true <;> by_cases ht : t q = true <;> simp [hs, ht, shared]
  simpa only [common, mul_one] using overlapIdentity f s t

/-- An overlap with trivial total square in the quotient can be removed.
The symmetric difference gives a divisor of the integer supplying the stock. -/
theorem exactDivisorOfNeutralOverlap {m A : ℕ} {G : Type*} [CommGroup G]
    (π : (ZMod m)ˣ →* G) (stock : Q → ℕ) (unit : Q → (ZMod m)ˣ)
    (stockResidue : ∀ q, (stock q : ZMod m) = (unit q : ZMod m))
    (available : (∏ q, stock q) ∣ A) (s t : Q → Bool) (α β : G)
    (hitsLeft : subproduct (fun q => π (unit q)) s = α)
    (hitsRight : subproduct (fun q => π (unit q)) t = β)
    (neutral : subproduct (fun q => π (unit q) ^ 2) (fun q => s q && t q) = 1) :
    ∃ d : ℕ, d ∣ A ∧ ∃ u : (ZMod m)ˣ, (d : ZMod m) = (u : ZMod m) ∧ π u = α * β := by
  let keep (q : Q) := s q ^^ t q
  refine ⟨subproduct stock keep, ?_, subproduct unit keep, ?_, ?_⟩
  · apply Dvd.dvd.trans _ available
    apply Finset.prod_dvd_prod_of_dvd
    intro q _
    split <;> simp
  · unfold subproduct
    rw [Nat.cast_prod, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro q _
    split <;> simp_all
  · unfold subproduct
    rw [map_prod]
    change (∏ q, π (if keep q then unit q else 1)) = α * β
    calc
      _ = subproduct (fun q => π (unit q)) keep := Finset.prod_congr rfl fun q _ => by
        by_cases h : keep q <;> simp [h]
      _ = α * β := by simpa only [keep, neutral, mul_one, hitsLeft, hitsRight]
                         using overlapIdentity (fun q => π (unit q)) s t

/-- The collision budget, measured only on factors with nontrivial square
in the quotient, produces an actual divisor of the available integer. -/
theorem exactQuotientDivisor {m A : ℕ} {G : Type*} [CommGroup G] [DecidableEq G]
    (π : (ZMod m)ˣ →* G) (stock : Q → ℕ) (unit : Q → (ZMod m)ˣ)
    (stockResidue : ∀ q, (stock q : ZMod m) = (unit q : ZMod m))
    (available : (∏ q, stock q) ∣ A)
    (w : I → ℝ) (v : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (s : I → Q → Bool) (t : J → Q → Bool) (α β : G)
    (hitsLeft : ∀ i, subproduct (fun q => π (unit q)) (s i) = α)
    (hitsRight : ∀ j, subproduct (fun q => π (unit q)) (t j) = β)
    (budget : (∑ q, load w (fun i k => decide (π (unit k) ^ 2 ≠ 1) && s i k) q *
        load v t q) < (∑ i, w i) * ∑ j, v j) :
    ∃ d : ℕ, d ∣ A ∧ ∃ u : (ZMod m)ˣ, (d : ZMod m) = (u : ZMod m) ∧ π u = α * β := by
  obtain ⟨i, j, compatible⟩ := compatiblePair w v _ t hw hv budget
  apply exactDivisorOfNeutralOverlap π stock unit stockResidue available (s i) (t j)
    α β (hitsLeft i) (hitsRight j)
  apply Finset.prod_eq_one
  intro q _
  by_cases hs : s i q = true <;> by_cases ht : t j q = true <;> simp [hs, ht]
  by_contra h
  exact compatible q (by simp [h, hs]) ht

end ErdosStraus.SingletonGluing
