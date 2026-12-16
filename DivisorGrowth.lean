import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import UpstreamTarget
import NormGluing

/-!
# Growth forced by a missing power of a translate

Let S be a finite set such that both S and gS lie in U.  If the
d-th translate of U misses U, then |U| ≤ d (|U| - |S|).  The proof
only needs left multiplication to be injective.  No commutativity
or finiteness assumption on the ambient group is needed.
-/

namespace ErdosStraus.DivisorGrowth

open ErdosStraus.Upstream

section Growth

variable {G : Type*} [Group G] [DecidableEq G] {g : G} {S U : Finset G}

/-- Points of U whose n-th translate is outside U. Intermediate
translates need not stay in U. -/
def outside (U : Finset G) (g : G) (n : ℕ) : Finset G :=
  U.filter (fun x => g^n*x ∉ U)

/-- If x belongs to S, then gx is still in U. Thus x can only
contribute at step n+1 if gx contributes at step n. -/
theorem outsideBound (sub : S ⊆ U) (step : ∀ x ∈ S, g*x ∈ U) (n : ℕ) :
    (outside U g n).card ≤ n*(U.card-S.card) := by
  induction n with
  | zero => simp [outside]
  | succ n ih =>
    have cover : outside U g (n+1) ⊆
        (outside U g n).image (fun y => g⁻¹*y) ∪ (U \ S) := by
      intro x hx
      obtain ⟨hu,miss⟩ := Finset.mem_filter.mp hx
      by_cases hs : x ∈ S
      · apply Finset.mem_union.mpr
        left
        refine Finset.mem_image.mpr ⟨g*x, Finset.mem_filter.mpr ⟨step x hs,?_⟩,?_⟩
        · simpa only [pow_succ, mul_assoc] using miss
        · simp
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu,hs⟩))
    calc
      _ ≤ _ := Finset.card_le_card cover
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (outside U g n).card + (U \ S).card :=
        Nat.add_le_add_right Finset.card_image_le _
      _ ≤ (n+1)*(U.card-S.card) := by
        rw [Finset.card_sdiff_of_subset sub, Nat.succ_mul]
        exact Nat.add_le_add_right ih _

/-- The conclusion holds even if U is larger than the union. -/
theorem growthOfSubset {d : ℕ} (sub : S ⊆ U) (step : ∀ x ∈ S, g*x ∈ U)
    (miss : ∀ x ∈ U, g^d*x ∉ U) :
    U.card ≤ d*(U.card-S.card) := by
  have all : outside U g d = U := Finset.filter_eq_self.mpr miss
  have bound := outsideBound sub step d
  rwa [all] at bound

/-- Adjoining the translate gS forces growth when U misses g^d U. -/
theorem growth {d : ℕ} (union : U = S ∪ S.image (fun x => g*x))
    (miss : ∀ x ∈ U, g^d*x ∉ U) :
    U.card ≤ d*(U.card-S.card) := by
  apply growthOfSubset (g := g) _ _ miss
  · intro x hx
    rw [union]
    exact Finset.mem_union.mpr (Or.inl hx)
  · intro x hx
    rw [union]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hx,rfl⟩))

/-- Equivalent form convenient for multiplying several successive
growth bounds. -/
theorem growthProduct {d : ℕ} (hd : 0 < d)
    (union : U = S ∪ S.image (fun x => g*x))
    (miss : ∀ x ∈ U, g^d*x ∉ U) :
    d*S.card ≤ (d-1)*U.card := by
  have sub : S ⊆ U := by rw [union]; exact Finset.subset_union_left
  have size := Finset.card_le_card sub
  have bound := growth union miss
  have a := Nat.mul_le_mul_left d size
  have b := Nat.mul_le_mul_right U.card hd
  rw [Nat.mul_sub] at bound
  rw [Nat.sub_mul,Nat.one_mul]
  omega

/-- The contrapositive produces a point together with its translate. -/
theorem overlap {d : ℕ} (union : U = S ∪ S.image (fun x => g*x))
    (small : d*(U.card-S.card) < U.card) :
    ∃ x ∈ U, g^d*x ∈ U := by
  by_contra fail
  exact (growth union (d := d) (fun x hx hit => fail ⟨x,hx,hit⟩)).not_gt small

end Growth

/-- The two divisors may share factors. Only the two individual
divisibilities and the congruence of their sum are required. -/
theorem orderedOfPair {p w s a b : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (row : 4*w = p+s) (da : a ∣ p*w) (db : b ∣ p*w) (hit : s ∣ a+b) :
    OrderedTarget p := by
  have hw : 0 < w := by have := hp.pos; omega
  have decomp := ErdosStraus.Norm.fromDivisorPair hp.pos hw row da db hit
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors r hp.eq_one_or_self_of_dvd decomp)

/-- A concrete application of the strict cardinality test. Each group
element in U must come from an actual divisor. The map need neither
be injective nor assign a separate divisor to each occurrence. -/
theorem orderedOfOverlap {G : Type*} [Group G] [DecidableEq G]
    {p w s d : ℕ} {g : G} {S U : Finset G}
    (hp : p.Prime) (r : p % 4 = 1) (row : 4*w = p+s)
    (union : U = S ∪ S.image (fun x => g*x))
    (small : d*(U.card-S.card) < U.card)
    (label : ℕ → G) (supply : ∀ x ∈ U, ∃ a, a ∣ p*w ∧ label a = x)
    (opposite : ∀ a b, a ∣ p*w → b ∣ p*w → label b = g^d*label a → s ∣ a+b) :
    OrderedTarget p := by
  obtain ⟨x,hx,hg⟩ := overlap union small
  obtain ⟨a,da,ha⟩ := supply x hx
  obtain ⟨b,db,hb⟩ := supply _ hg
  exact orderedOfPair hp r row da db (opposite a b da db (by rw [ha,hb]))

/-- In the unit group modulo the shift, the power condition alone
turns the overlap into a pair of opposite divisor residues. -/
theorem orderedOfResidueOverlap {p w s d : ℕ} {g : (ZMod s)ˣ}
    {S U : Finset (ZMod s)ˣ} (hp : p.Prime) (r : p % 4 = 1)
    (row : 4*w = p+s) (power : ((g^d : (ZMod s)ˣ) : ZMod s) = -1)
    (union : U = S ∪ S.image (fun x => g*x))
    (small : d*(U.card-S.card) < U.card)
    (supply : ∀ x ∈ U, ∃ a : ℕ, a ∣ p*w ∧ (a : ZMod s) = (x : ZMod s)) :
    OrderedTarget p := by
  obtain ⟨x,hx,hg⟩ := overlap union small
  obtain ⟨a,da,ha⟩ := supply x hx
  obtain ⟨b,db,hb⟩ := supply _ hg
  apply orderedOfPair hp r row da db
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ha, hb, Units.val_mul,
    power, neg_one_mul, add_neg_cancel]

end ErdosStraus.DivisorGrowth
