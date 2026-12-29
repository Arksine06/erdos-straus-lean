import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite switch moment for the many-rows argument, Section 6

All averages are finite weighted sums conditional on a fixed small residue.
Coordinate spaces may depend on the prime and the range. Using a dependent
product puts distinct ranges on disjoint sets of independent coordinates.
-/

noncomputable section

namespace ErdosStraus.SwitchMoment

open Finset

section Orthogonality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  (w Y : (i : ι) → Ω i → ℝ)

/-- The interaction of two squarefree monomials under a product law.
A coordinate in exactly one support kills the entire product. -/
theorem monomial_inner
    (hw : ∀ i, ∑ x, w i x = 1)
    (hY : ∀ i, ∑ x, w i x * Y i x = 0)
    (D E : Finset ι) :
    (∑ ω : ∀ i, Ω i, (∏ i, w i (ω i)) *
      ((∏ i ∈ D, Y i (ω i)) * ∏ i ∈ E, Y i (ω i))) =
    if D = E then ∏ i ∈ D, ∑ x, w i x * Y i x ^ 2 else 0 := by
  let pair (i : ι) (x : Ω i) := w i x *
    ((if i ∈ D then Y i x else 1) * (if i ∈ E then Y i x else 1))
  calc
    _ = ∏ i, ∑ x, pair i x := by
      rw [Fintype.prod_sum pair]
      apply sum_congr rfl
      intro ω _
      simp only [pair, prod_mul_distrib, prod_ite_mem_eq]
    _ = _ := by
      split
      next he =>
        subst E
        rw [← prod_ite_mem_eq D (fun i ↦ ∑ x, w i x * Y i x ^ 2)]
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ D <;> simp [pair, hi, hw, pow_two]
      next hne =>
        by_contra hn
        apply hne
        ext i
        have nz : ∑ x, pair i x ≠ 0 :=
          fun hz ↦ hn (prod_eq_zero (mem_univ i) hz)
        by_cases hd : i ∈ D <;> by_cases he : i ∈ E <;>
          simp [pair, hd, he, hY] at nz ⊢

/-- Exact diagonal identity for any family of distinct supports. -/
theorem diagonal
    (hw : ∀ i, ∑ x, w i x = 1)
    (hY : ∀ i, ∑ x, w i x * Y i x = 0)
    (F : Finset (Finset ι)) :
    (∑ ω : ∀ i, Ω i, (∏ i, w i (ω i)) *
      (∑ D ∈ F, ∏ i ∈ D, Y i (ω i)) ^ 2) =
    ∑ D ∈ F, ∏ i ∈ D, ∑ x, w i x * Y i x ^ 2 := by
  simp only [pow_two, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  rw [sum_comm]
  simp only [monomial_inner w Y hw hY, sum_ite_eq, if_pos hD, pow_two]

end Orthogonality

section Switch

variable {A : Type*} [Fintype A] (μ S : A → ℝ) (r : ℝ)

/-- The mean of the score before thinning. -/
def mean : ℝ := ∑ a, μ a * S a

/-- Append a fresh Bernoulli switch to an observation. -/
def mass (z : A × Bool) : ℝ := μ z.1 * (if z.2 then r else 1 - r)

/-- A single factor in the many-rows polynomial. -/
def factor (z : A × Bool) : ℝ := r * mean μ S - (if z.2 then S z.1 else 0)

omit [Fintype A] in
theorem mass_nonneg (hμ : ∀ a, 0 ≤ μ a) (hr : 0 ≤ r) (hr' : r ≤ 1) (z : A × Bool) :
    0 ≤ mass μ r z := by
  apply mul_nonneg (hμ _)
  split
  · exact hr
  · exact sub_nonneg.mpr hr'

theorem mass_total (h : ∑ a, μ a = 1) :
    ∑ z, mass μ r z = 1 := by
  rw [Fintype.sum_prod_type, ← h]
  apply sum_congr rfl
  intro a _
  simp [mass]
  ring

theorem factor_centered (h : ∑ a, μ a = 1) :
    ∑ z, mass μ r z * factor μ S r z = 0 := by
  calc
    _ = ∑ a, (μ a * (r * mean μ S) - r * (μ a * S a)) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      simp [mass, factor]
      ring
    _ = 0 := by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum, h, one_mul]
      exact sub_self _

/-- An explicit second moment gives the bound using only the score range. -/
theorem factor_second (h : ∑ a, μ a = 1) (hμ : ∀ a, 0 ≤ μ a)
    (hS : ∀ a, 0 ≤ S a) (hS' : ∀ a, S a ≤ 1) (hr : 0 ≤ r) :
    ∑ z, mass μ r z * factor μ S r z ^ 2 ≤ r * mean μ S := by
  calc
    _ = ∑ a, (μ a * (r * mean μ S) ^ 2 - (2 * (r * mean μ S) * r) * (μ a * S a)
          + r * (μ a * S a ^ 2)) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      simp [mass, factor]
      ring
    _ = r * (∑ a, μ a * S a ^ 2) - (r * mean μ S) ^ 2 := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum, h]
      unfold mean
      ring
    _ ≤ r * mean μ S := by
      apply le_trans (sub_le_self _ (sq_nonneg _))
      apply mul_le_mul_of_nonneg_left _ hr
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hμ a)
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hS' a) (hS a)

end Switch

section Symmetric

variable {ι : Type*} [DecidableEq ι]

/-- Splitting by membership of the new coordinate. -/
theorem elementary_insert (s : Finset ι) (f : ι → ℝ) (a : ι) (ha : a ∉ s) (k : ℕ) :
    (∑ D ∈ (insert a s).powersetCard (k + 1), ∏ i ∈ D, f i) =
    (∑ D ∈ s.powersetCard (k + 1), ∏ i ∈ D, f i) +
    f a * (∑ D ∈ s.powersetCard k, ∏ i ∈ D, f i) := by
  have hnot {D : Finset ι} {m : ℕ} (hD : D ∈ s.powersetCard m) : a ∉ D :=
    fun h ↦ ha ((mem_powersetCard.mp hD).1 h)
  have hd : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro D hD hE
    obtain ⟨E, _, rfl⟩ := mem_image.mp hE
    exact hnot hD (mem_insert_self _ _)
  have hinj : Set.InjOn (insert a) (↑(s.powersetCard k) : Set (Finset ι)) := by
    intro D hD E hE h
    simpa only [erase_insert (hnot hD), erase_insert (hnot hE)] using
      congrArg (fun T : Finset ι ↦ T.erase a) h
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image hinj, mul_sum]
  congr 1
  apply sum_congr rfl
  intro D hD
  exact prod_insert (hnot hD)

private theorem power_two_terms (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    y ^ (n + 1) + (n + 1 : ℝ) * x * y ^ n ≤ (x + y) ^ (n + 1) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    push_cast
    calc
      _ ≤ y ^ (n + 1 + 1) + (n + 1 + 1 : ℝ) * x * y ^ (n + 1) +
          (n + 1 : ℝ) * x ^ 2 * y ^ n := le_add_of_nonneg_right (by positivity)
      _ = (y ^ (n + 1) + (n + 1 : ℝ) * x * y ^ n) * (x + y) := by ring
      _ ≤ (x + y) ^ (n + 1) * (x + y) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
      _ = _ := (pow_succ _ _).symm

/-- The factorial bound for elementary symmetric sums, including zero and
oversized degrees. It does not require a bound on individual summands. -/
theorem elementary_le (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    (∑ D ∈ s.powersetCard k, ∏ i ∈ D, f i) ≤ (∑ i ∈ s, f i) ^ k / k.factorial := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < k.factorial)).mpr
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp
  | @insert a s ha ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [elementary_insert s f a ha, sum_insert ha]
      let Y := ∑ i ∈ s, f i
      have hY : 0 ≤ Y := sum_nonneg fun i _ ↦ hf i
      apply le_trans _ (power_two_terms _ Y (hf a) hY k)
      rw [add_mul]
      apply add_le_add (ih (k + 1))
      calc
        _ = (k + 1 : ℝ) * f a *
            ((∑ D ∈ s.powersetCard k, ∏ i ∈ D, f i) * (k.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih k) (mul_nonneg (by positivity) (hf a))

end Symmetric

section OneRange

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  (μ S : (i : ι) → Ω i → ℝ) (r : ℝ)

/-- The probability of the entire observation and switch vector in one range. -/
def law (ω : ∀ i, Ω i × Bool) : ℝ := ∏ i, mass (μ i) r (ω i)

/-- The contribution of one range to the polynomial U. -/
def polynomial (k : ℕ) (ω : ∀ i, Ω i × Bool) : ℝ :=
  ∑ D ∈ univ.powersetCard k, ∏ i ∈ D, factor (μ i) (S i) r (ω i)

theorem law_total (h : ∀ i, ∑ a, μ i a = 1) :
    ∑ ω, law μ r ω = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun i ↦ mass (μ i) r)]
  exact prod_eq_one fun i _ ↦ mass_total _ _ (h i)

omit [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem law_nonneg (hμ : ∀ i a, 0 ≤ μ i a) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ω : ∀ i, Ω i × Bool) : 0 ≤ law μ r ω :=
  prod_nonneg fun i _ ↦ mass_nonneg _ _ (hμ i) hr hr' _

/-- A single range admits any prescribed selection size. -/
theorem one_range (h : ∀ i, ∑ a, μ i a = 1) (hμ : ∀ i a, 0 ≤ μ i a)
    (hS : ∀ i a, 0 ≤ S i a) (hS' : ∀ i a, S i a ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (k : ℕ) :
    (∑ ω, law μ r ω * polynomial μ S r k ω ^ 2) ≤
      (r * ∑ i, mean (μ i) (S i)) ^ k / k.factorial := by
  have hmean (i : ι) : 0 ≤ r * mean (μ i) (S i) :=
    mul_nonneg hr (sum_nonneg fun a _ ↦ mul_nonneg (hμ i a) (hS i a))
  unfold law polynomial
  rw [diagonal (fun i ↦ mass (μ i) r) (fun i ↦ factor (μ i) (S i) r)
    (fun i ↦ mass_total _ _ (h i)) (fun i ↦ factor_centered _ _ _ (h i)), mul_sum]
  apply le_trans _ (elementary_le univ _ hmean k)
  apply sum_le_sum
  intro D _
  apply prod_le_prod
  · intro i _
    exact sum_nonneg fun z _ ↦ mul_nonneg (mass_nonneg _ _ (hμ i) hr hr' z) (sq_nonneg _)
  · intro i _
    exact factor_second _ _ _ (h i) (hμ i) (hS i) (hS' i) hr

end OneRange

section Ranges

variable {J : Type*} [Fintype J] [DecidableEq J]
  {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {Ω : (j : J) → I j → Type*} [∀ j i, Fintype (Ω j i)]
  (μ S : (j : J) → (i : I j) → Ω j i → ℝ)
  (r : ℝ) (k : J → ℕ)

/-- The finite conditional estimate in (4), before taking the maximum over
small residues. Independent ranges can have different sizes and degrees. -/
theorem many_ranges
    (h : ∀ j i, ∑ a, μ j i a = 1) (hμ : ∀ j i a, 0 ≤ μ j i a)
    (hS : ∀ j i a, 0 ≤ S j i a) (hS' : ∀ j i a, S j i a ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∑ ω : ∀ j i, Ω j i × Bool, (∏ j, law (μ j) r (ω j)) *
      (∏ j, polynomial (μ j) (S j) r (k j) (ω j)) ^ 2) ≤
    ∏ j, (r * ∑ i, mean (μ j i) (S j i)) ^ k j / (k j).factorial := by
  let G (j : J) (z : ∀ i, Ω j i × Bool) :=
    law (μ j) r z * polynomial (μ j) (S j) r (k j) z ^ 2
  calc
    _ = ∏ j, ∑ z, G j z := by
      rw [Fintype.prod_sum G]
      apply sum_congr rfl
      intro ω _
      simp only [G, prod_mul_distrib, prod_pow]
    _ ≤ _ := by
      apply prod_le_prod
      · intro j _
        exact sum_nonneg fun z _ ↦ mul_nonneg (law_nonneg _ _ (hμ j) hr hr' z) (sq_nonneg _)
      · intro j _
        exact one_range _ _ _ (h j) (hμ j) (hS j) (hS' j) hr hr' _

/-- The first bound in (4) under a finite product law conditional on the
small residue. Here M indexes those residues, ν gives their probabilities,
and T m is the score function after conditioning on m. The arithmetic
identification of this product law by the CRT is a separate step. -/
theorem averaged_ranges {M : Type*} [Fintype M] [Nonempty M]
    (ν : M → ℝ) (T : M → (j : J) → (i : I j) → Ω j i → ℝ)
    (hν : ∀ m, 0 ≤ ν m) (ht : ∑ m, ν m = 1)
    (h : ∀ j i, ∑ a, μ j i a = 1) (hμ : ∀ j i a, 0 ≤ μ j i a)
    (hT : ∀ m j i a, 0 ≤ T m j i a) (hT' : ∀ m j i a, T m j i a ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∑ m, ν m * ∑ ω : ∀ j i, Ω j i × Bool, (∏ j, law (μ j) r (ω j)) *
      (∏ j, polynomial (μ j) (T m j) r (k j) (ω j)) ^ 2) ≤
    univ.sup' univ_nonempty (fun m ↦
      ∏ j, (r * ∑ i, mean (μ j i) (T m j i)) ^ k j / (k j).factorial) := by
  let bound (m : M) := ∏ j, (r * ∑ i, mean (μ j i) (T m j i)) ^ k j / (k j).factorial
  let peak := univ.sup' univ_nonempty bound
  calc
    _ ≤ ∑ m, ν m * peak := by
      apply sum_le_sum
      intro m _
      apply mul_le_mul_of_nonneg_left _ (hν m)
      exact (many_ranges μ (T m) r k h hμ (hT m) (hT' m) hr hr').trans
        (show bound m ≤ peak from le_sup' bound (mem_univ m))
    _ = _ := by rw [← sum_mul, ht, one_mul]

end Ranges

end ErdosStraus.SwitchMoment
