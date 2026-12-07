import CharacterObstruction

/-!
# The Jacobi symbol with denominator 253

For an odd prime q the Legendre symbol is zero on multiples of q, one on
nonzero squares modulo q, and minus one on the other residues. For a factored
odd denominator the Jacobi symbol is the product of the Legendre symbols of
its prime factors, retaining multiplicity. Here the denominator is fixed;
the proof certifies the prime factorization 253 = 11 * 23.
-/

namespace ErdosStraus.Character

/-- Legendre symbol for an odd prime denominator, computed by a bounded root test. -/
def legendreAt (a q : Nat) : Int :=
  if a % q = 0 then 0
  else if ∃ t : Fin q, (t.val * t.val) % q = a % q then 1 else -1

private def OddPrime (q : Nat) : Prop :=
  q % 2 = 1 ∧ 1 < q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

private theorem oddPrimeOfTable (q : Nat) (ho : q % 2 = 1) (hq : 1 < q)
    (ht : ∀ d : Fin (q + 1), d.val ∣ q → d.val = 1 ∨ d.val = q) : OddPrime q := by
  refine ⟨ho, hq, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0 < q) hd
  exact ht ⟨d, by omega⟩ hd

private structure OddPrimeFactorization (n : Nat) where
  factors : List Nat
  product_eq : factorProduct factors = n
  odd_prime : ∀ q ∈ factors, OddPrime q

private def factors253 : OddPrimeFactorization 253 where
  factors := [11, 23]
  product_eq := by decide
  odd_prime := by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> apply oddPrimeOfTable <;> decide

private def jacobiOfFactorization {n : Nat} (a : Nat) (f : OddPrimeFactorization n) : Int :=
  f.factors.foldr (fun q z => legendreAt a q * z) 1

def jacobi253 (a : Nat) : Int := jacobiOfFactorization a factors253

theorem jacobi253_eq (a : Nat) : jacobi253 a = legendreAt a 11 * legendreAt a 23 := by
  change _ * (_ * 1) = _
  rw [Int.mul_one]

theorem legendreAt_zero_iff (a q : Nat) : legendreAt a q = 0 ↔ q ∣ a := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold legendreAt
  split
  · simp_all
  · split <;> simp_all

/-- This includes all numerators that share exactly one prime with 253. -/
theorem jacobi253_zero_iff (a : Nat) : jacobi253 a = 0 ↔ 11 ∣ a ∨ 23 ∣ a := by
  rw [jacobi253_eq, Int.mul_eq_zero, legendreAt_zero_iff, legendreAt_zero_iff]

private theorem negOfNonSquare {q a : Nat} (hq : 0 < q) (hn : ¬ SquareMod q a) :
    legendreAt a q = -1 := by
  have nz : a % q ≠ 0 := by
    intro h
    exact hn ⟨0, by simp [h]⟩
  have noRoot := fun h => hn ((boundedRoot hq).mpr h)
  unfold legendreAt
  rw [if_neg nz, if_neg noRoot]

/-- Both local signs are negative at this input. Their product is positive. -/
theorem doubleNegativeJacobi253 (p : Nat)
    (hr : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921) :
    legendreAt p 11 = -1 ∧ legendreAt p 23 = -1 ∧ jacobi253 p = 1 := by
  obtain ⟨h11, h23⟩ := doubleNegativeRows p hr
  have s11 := negOfNonSquare (by decide : 0 < 11) h11
  have s23 := negOfNonSquare (by decide : 0 < 23) h23
  exact ⟨s11, s23, by rw [jacobi253_eq, s11, s23]; decide⟩

/-- A positive Jacobi symbol can occur with no square root modulo 253. -/
theorem doubleNegativeNoCompositeRoot (p : Nat)
    (hr : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921) :
    ¬ SquareMod 253 p := by
  rintro ⟨x, hx⟩
  have hdiv : 11 ∣ 253 := by decide
  apply (doubleNegativeRows p hr).1
  exact ⟨x, (Nat.mod_mod_of_dvd (x * x) hdiv).symm.trans
    ((congrArg (fun a : Nat => a % 11) hx).trans (Nat.mod_mod_of_dvd p hdiv))⟩

end ErdosStraus.Character
