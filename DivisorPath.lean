import RatioGluing
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # A path bound for actual divisor classes

The word of ratios measures the growth of one product set. Its letters
are never charged to the integer budget as extra factors. The word need
not be shortest, and its endpoint need not have order two.
-/

namespace ErdosStraus.DivisorPath

open scoped Pointwise
open ErdosStraus.RatioGluing ErdosStraus.SignedRatios

variable {G : Type*} [CommGroup G] [DecidableEq G]

omit [CommGroup G] in
private theorem triangle (A B C : Finset G) :
    (A ∪ C).card + B.card ≤ (A ∪ B).card + (B ∪ C).card := by
  rw [← Finset.card_union_add_card_inter (A ∪ B) (B ∪ C)]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    exact Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_right)
  · exact Finset.card_le_card (Finset.subset_inter Finset.subset_union_right
      Finset.subset_union_left)

private theorem shiftSubset (A : Finset G) {S : Finset G} {s : G}
    (hs : s ∈ S) : s • A ⊆ A*S := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hz
  change s*x ∈ A*S
  rw [mul_comm s x]
  exact Finset.mul_mem_mul hx hs

/-- Both translates fit in the same product set after shifting by the
denominator of the step. -/
theorem stepBound (A S : Finset G) {g : G} (allowed : g ∈ S/S) :
    (A ∪ g • A).card ≤ (A*S).card := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_div.mp allowed
  rw [← Finset.card_smul_finset y (A ∪ (x/y) • A), Finset.smul_finset_union,
    ← mul_smul, mul_div_cancel]
  exact Finset.card_le_card (Finset.union_subset (shiftSubset A hy) (shiftSubset A hx))

/-- The triangle inequality along a word, with no truncated subtraction. -/
theorem wordBound (A S : Finset G) (word : List G)
    (allowed : ∀ g ∈ word, g ∈ S/S) :
    (A ∪ word.prod • A).card + word.length * A.card ≤
      A.card + word.length * (A*S).card := by
  induction word with
  | nil => simp
  | cons g rest ih =>
    have first := stepBound A S (allowed g (by simp))
    have tail := ih (fun x hx => allowed x (by simp [hx]))
    have link := triangle A (g • A) (g • (rest.prod • A))
    rw [← Finset.smul_finset_union, Finset.card_smul_finset,
      Finset.card_smul_finset] at link
    rw [List.prod_cons, mul_smul, List.length_cons, Nat.succ_mul, Nat.succ_mul]
    omega

private theorem boundOfEnds [Fintype G] (A S : Finset G) {goal : G}
    (word : List G) (allowed : ∀ g ∈ word, g ∈ S/S)
    (apart : Disjoint (A*S) (goal • (A*S))) (ends : Disjoint A (word.prod • A)) :
    2*(word.length+1)*A.card ≤ word.length*Fintype.card G := by
  have path := wordBound A S word allowed
  rw [Finset.card_union_of_disjoint ends, Finset.card_smul_finset] at path
  have cost : (word.length+1)*A.card ≤ word.length*(A*S).card := by
    rw [Nat.succ_mul]
    omega
  have half := ((A*S) ∪ goal • (A*S)).card_le_univ
  rw [Finset.card_union_of_disjoint apart, Finset.card_smul_finset, ← two_mul] at half
  calc
    _ = 2*((word.length+1)*A.card) := by ring
    _ ≤ 2*(word.length*(A*S).card) := Nat.mul_le_mul_left 2 cost
    _ = word.length*(2*(A*S).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ half

/-- A missing endpoint forces a strict improvement over the half-group
threshold. The set S only has to be nonempty. -/
theorem missingWordBound [Fintype G] (A S : Finset G) (nonempty : S.Nonempty)
    (word : List G) (allowed : ∀ g ∈ word, g ∈ S/S)
    (apart : Disjoint (A*S) (word.prod • (A*S))) :
    2*(word.length+1)*A.card ≤ word.length*Fintype.card G := by
  apply boundOfEnds A S word allowed apart
  obtain ⟨s, hs⟩ := nonempty
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have start := shiftSubset A hs (Finset.smul_mem_smul_finset hx)
  have last : s • x ∈ s • (word.prod • A) := Finset.smul_mem_smul_finset hy
  rw [smul_comm s word.prod A] at last
  exact Finset.disjoint_left.mp apart start
    (Finset.smul_finset_subset_smul_finset (shiftSubset A hs) last)

/-- One step can be omitted. If the endpoint is (x/y)w and a = wb,
then ax = ((x/y)w)by would belong to both product sets. Hence the
translate by the shorter word w already misses A. -/
theorem shorterWordBound [Fintype G] (A S : Finset G)
    (word : List G) (allowed : ∀ g ∈ word, g ∈ S/S)
    (apart : Disjoint (A*S) (word.prod • (A*S))) :
    2*word.length*A.card ≤ (word.length-1)*Fintype.card G := by
  cases word with
  | nil => simp
  | cons g rest =>
    have first := allowed g (by simp)
    have tail : ∀ x ∈ rest, x ∈ S/S := fun x hx => allowed x (by simp [hx])
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_div.mp first
    rw [List.prod_cons] at apart
    rw [List.length_cons, Nat.add_sub_cancel]
    apply boundOfEnds A S rest tail apart
    apply Finset.disjoint_left.mpr
    intro a ha hwa
    obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hwa
    apply Finset.disjoint_left.mp apart (Finset.mul_mem_mul ha hx)
    refine Finset.mem_smul_finset.mpr ⟨b*y, Finset.mul_mem_mul hb hy, ?_⟩
    change (x/y*rest.prod)*(b*y) = rest.prod*b*x
    calc
      _ = (x/y*y)*(rest.prod*b) := by ac_rfl
      _ = _ := by rw [div_mul_cancel, mul_comm]

variable {t N Y H : ℕ}

/-- The gcd of two divisors can be removed from both sides. The
remaining numerator and denominator fit simultaneously in N. -/
theorem actualOfDivisors {u v : ℕ} (unit : t.Coprime N) (hu : u ∣ N) (hv : v ∣ N)
    {a b : (ZMod t)ˣ} (ha : (a : ZMod t) = u) (hb : (b : ZMod t) = v) :
    Actual N (a/b) := by
  obtain ⟨x, y, cop, fx, fy⟩ := Nat.exists_coprime u v
  have budget := cop.mul_dvd_of_dvd_of_dvd
    ((show x ∣ u from ⟨_, fx⟩).trans hu) ((show y ∣ v from ⟨_, fy⟩).trans hv)
  have hg := unit.of_dvd_right ((Nat.gcd_dvd_left u v).trans hu)
  refine ⟨x, y, budget, ?_⟩
  apply (ZMod.unitOfCoprime (Nat.gcd u v) hg.symm).mul_left_inj.mp
  rw [ZMod.coe_unitOfCoprime, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    ← fx, ← fy, ← ha, ← hb, ← Units.val_mul, div_mul_cancel]

variable [Fintype G]

/-- Distinct images of unit divisors under an arbitrary group map. -/
noncomputable def divisorClasses (π : (ZMod t)ˣ →* G) (N : ℕ) : Finset G := by
  classical
  exact Finset.univ.filter fun z =>
    ∃ d : ℕ, d ∣ N ∧ ∃ a : (ZMod t)ˣ, (a : ZMod t) = d ∧ π a = z

omit [DecidableEq G] in
theorem memDivisorClasses (π : (ZMod t)ˣ →* G) {z : G} :
    z ∈ divisorClasses π N ↔
      ∃ d : ℕ, d ∣ N ∧ ∃ a : (ZMod t)ˣ, (a : ZMod t) = d ∧ π a = z := by
  classical
  simp [divisorClasses]

private theorem liftProduct (π : (ZMod t)ˣ →* G) (budget : Y*H ∣ N) {z : G}
    (hz : z ∈ divisorClasses π Y * divisorClasses π H) :
    ∃ d : ℕ, d ∣ N ∧ ∃ a : (ZMod t)ˣ, (a : ZMod t) = d ∧ π a = z := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hz
  obtain ⟨u, hu, a, ha, rfl⟩ := (memDivisorClasses π).mp hx
  obtain ⟨v, hv, b, hb, rfl⟩ := (memDivisorClasses π).mp hy
  exact ⟨u*v, (mul_dvd_mul hu hv).trans budget, a*b,
    by rw [Units.val_mul, ha, hb, Nat.cast_mul], map_mul π a b⟩

/-- Overlap of the two projected product sets gives an actual ratio
with the prescribed image. -/
theorem disjointOfMissing (π : (ZMod t)ˣ →* G) (budget : Y*H ∣ N) (unit : t.Coprime N)
    {goal : G} (missing : ∀ z : (ZMod t)ˣ, Actual N z → π z ≠ goal) :
    Disjoint (divisorClasses π Y * divisorClasses π H)
      (goal • (divisorClasses π Y * divisorClasses π H)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, ey, rfl⟩ := Finset.mem_smul_finset.mp hy
  obtain ⟨u, hu, a, ha, ax⟩ := liftProduct π budget hx
  obtain ⟨v, hv, b, hb, by'⟩ := liftProduct π budget ey
  apply missing (a/b) (actualOfDivisors unit hu hv ha hb)
  change π a = goal*y at ax
  rw [map_div, ax, by', mul_div_cancel_right]

/-- The path estimate for actual divisor classes in any finite image.
The auxiliary word never changes the original budget YH dividing N. -/
theorem projectedDivisorBound (π : (ZMod t)ˣ →* G) (budget : Y*H ∣ N) (unit : t.Coprime N)
    (word : List G) (allowed : ∀ g ∈ word, g ∈ divisorClasses π H / divisorClasses π H)
    (missing : ∀ z : (ZMod t)ˣ, Actual N z → π z ≠ word.prod) :
    2*(word.length+1)*(divisorClasses π Y).card ≤ word.length*Fintype.card G := by
  have nonempty : (divisorClasses π H).Nonempty :=
    ⟨1, (memDivisorClasses π).mpr ⟨1, one_dvd _, 1, by simp, map_one π⟩⟩
  exact missingWordBound _ _ nonempty word allowed (disjointOfMissing π budget unit missing)

/-- The shorter path estimate in every finite image. -/
theorem shorterProjectedBound (π : (ZMod t)ˣ →* G) (budget : Y*H ∣ N) (unit : t.Coprime N)
    (word : List G) (allowed : ∀ g ∈ word, g ∈ divisorClasses π H / divisorClasses π H)
    (missing : ∀ z : (ZMod t)ˣ, Actual N z → π z ≠ word.prod) :
    2*word.length*(divisorClasses π Y).card ≤ (word.length-1)*Fintype.card G :=
  shorterWordBound _ _ word allowed (disjointOfMissing π budget unit missing)

/-- Exceeding the path threshold in the original group supplies a pair
of actual factors with product dividing N and sum divisible by t. -/
theorem hitOfLargeDivisorSet [NeZero t] (budget : Y*H ∣ N) (unit : t.Coprime N)
    (word : List (ZMod t)ˣ) (endpoint : word.prod = -1)
    (allowed : ∀ g ∈ word, g ∈ divisorClasses (MonoidHom.id (ZMod t)ˣ) H /
      divisorClasses (MonoidHom.id (ZMod t)ˣ) H)
    (large : (word.length-1)*Fintype.card (ZMod t)ˣ <
      2*word.length*(divisorClasses (MonoidHom.id (ZMod t)ˣ) Y).card) :
    Hit t N := by
  by_contra absent
  apply large.not_ge (shorterProjectedBound _ budget unit word allowed ?_)
  intro z actual eqn
  change z = word.prod at eqn
  rw [eqn, endpoint] at actual
  obtain ⟨u, v, factors, ratio⟩ := actual
  apply absent
  refine ⟨u, v, factors, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← ratio, Units.val_neg, Units.val_one,
    neg_one_mul, neg_add_cancel]

end ErdosStraus.DivisorPath
