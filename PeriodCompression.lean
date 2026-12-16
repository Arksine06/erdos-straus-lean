import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Deleting stationary steps in a subset-product computation

The order of the input is arbitrary. A stationary step can be
deleted without changing the final set, and its label stabilizes
that set. All counts below include repeated occurrences. Finiteness
of the ambient commutative group is not needed.
-/

namespace ErdosStraus.PeriodCompression

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {S T : Finset G} {g x : G} {L M : List G}

/-- A step allows either omitting the new label or using it once. -/
def step (S : Finset G) (g : G) : Finset G :=
  S ∪ S.image (g * ·)

/-- Read from left to right, starting at an arbitrary initial set. -/
def run (S : Finset G) (L : List G) : Finset G := L.foldl step S

def products (L : List G) : Finset G := run {1} L

@[simp] theorem run_nil : run S [] = S := rfl
@[simp] theorem run_cons : run S (g :: L) = run (step S g) L := rfl

theorem subsetStep (S : Finset G) (g : G) : S ⊆ step S g :=
  Finset.subset_union_left

/-- A sublist selects positions, so repetitions in the input are meaningful. -/
theorem memRun : x ∈ run S L ↔ ∃ a ∈ S, ∃ D : List G, D.Sublist L ∧ x = a*D.prod := by
  induction L generalizing S with
  | nil =>
    simp
  | cons g L ih =>
    rw [run_cons, ih]
    constructor
    · rintro ⟨b,hb,D,hD,rfl⟩
      rcases Finset.mem_union.mp hb with h | h
      · exact ⟨b,h,D,hD.cons g,rfl⟩
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        exact ⟨a,ha,g::D,hD.cons_cons g,by rw [List.prod_cons]; ac_rfl⟩
    · rintro ⟨a,ha,D,hD,rfl⟩
      cases hD with
      | cons _ h => exact ⟨a,subsetStep S g ha,_,h,rfl⟩
      | cons_cons _ h =>
        exact ⟨g*a,Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ ha)),_,h,
          by rw [List.prod_cons]; ac_rfl⟩

theorem memProducts : x ∈ products L ↔ ∃ D : List G, D.Sublist L ∧ x = D.prod := by
  simp [products, memRun]

theorem oneMem (L : List G) : (1 : G) ∈ products L :=
  memProducts.mpr ⟨[],List.nil_sublist L,rfl⟩

private theorem transport (h : L.Perm M) : products L ⊆ products M := by
  intro x hx
  obtain ⟨D,hD,rfl⟩ := memProducts.mp hx
  obtain ⟨E,p,q⟩ := List.exists_perm_sublist hD h
  exact memProducts.mpr ⟨E,q,p.prod_eq.symm⟩

theorem productsPerm (h : L.Perm M) : products L = products M :=
  Finset.Subset.antisymm (transport h) (transport h.symm)

/-- Periods of a finite set, defined by equality of translates. -/
def stabilizer (S : Finset G) : Subgroup G where
  carrier := {g | S.image (g * ·) = S}
  one_mem' := by
    change S.image ((1 : G) * ·) = S
    simp
  mul_mem' := by
    intro a b ha hb
    change S.image (a * ·) = S at ha
    change S.image (b * ·) = S at hb
    change S.image (a*b * ·) = S
    calc
      _ = (S.image (b * ·)).image (a * ·) := by
        simp only [Finset.image_image, Function.comp_def, mul_assoc]
      _ = S := by rw [hb,ha]
  inv_mem' := by
    intro a ha
    change S.image (a * ·) = S at ha
    change S.image (a⁻¹ * ·) = S
    have eq := congrArg (fun U : Finset G => U.image (a⁻¹ * ·)) ha
    simpa [Finset.image_image] using eq.symm

/-- No growth is equivalent to genuine equality of the two translates. -/
theorem stepEqIff : step S g = S ↔ g ∈ stabilizer S := by
  change S ∪ S.image (g * ·) = S ↔ S.image (g * ·) = S
  constructor
  · intro h
    apply Finset.eq_of_subset_of_card_le (Finset.union_eq_left.mp h)
    exact (Finset.card_image_of_injective S (fun _ _ e => mul_left_cancel e)).ge
  · intro h
    rw [h,Finset.union_idempotent]

theorem translateMem (hg : g ∈ stabilizer S) (hx : x ∈ S) : g*x ∈ S := by
  change S.image (g * ·) = S at hg
  exact hg ▸ (show g*x ∈ S.image (g * ·) from Finset.mem_image_of_mem _ hx)

/-- Commutativity makes every current period persist at later steps. -/
theorem stabilizerStep (S : Finset G) (g : G) :
    stabilizer S ≤ stabilizer (step S g) := by
  intro a ha
  change S.image (a * ·) = S at ha
  change (step S g).image (a * ·) = step S g
  have comm : (S.image (g * ·)).image (a * ·) = (S.image (a * ·)).image (g * ·) := by
    simp only [Finset.image_image, Function.comp_def, mul_left_comm a g]
  rw [step,Finset.image_union,comm,ha]

theorem stabilizerRun (S : Finset G) (L : List G) :
    stabilizer S ≤ stabilizer (run S L) := by
  induction L generalizing S with
  | nil => exact le_rfl
  | cons g L ih => exact (stabilizerStep S g).trans (ih _)

/-- Every occurrence that strictly enlarges the current set is kept. -/
def kept (S : Finset G) : List G → List G
  | [] => []
  | g::L => if step S g = S then kept S L else g :: kept (step S g) L

/-- The complementary ordered list of deleted occurrences. -/
def removed (S : Finset G) : List G → List G
  | [] => []
  | g::L => if step S g = S then g :: removed S L else removed (step S g) L

theorem keptSublist (S : Finset G) (L : List G) : (kept S L).Sublist L := by
  induction L generalizing S with
  | nil => exact .slnil
  | cons g L ih =>
    rw [kept]
    split
    · exact (ih S).cons g
    · exact (ih _).cons_cons g

theorem runKept (S : Finset G) (L : List G) : run S (kept S L) = run S L := by
  induction L generalizing S with
  | nil => rfl
  | cons g L ih =>
    rw [kept,run_cons]
    split
    · next h => rw [h,ih]
    · exact ih _

theorem keptLength (S : Finset G) (L : List G) :
    S.card + (kept S L).length ≤ (run S L).card := by
  induction L generalizing S with
  | nil => simp [kept]
  | cons g L ih =>
    rw [kept,run_cons]
    split
    · next h => rw [h]; exact ih _
    · next h =>
        have lt := Finset.card_lt_card (show S ⊂ step S g from
          ⟨subsetStep S g,fun sub => h (Finset.Subset.antisymm sub (subsetStep S g))⟩)
        have tail := ih (step S g)
        rw [List.length_cons]
        omega

theorem removedMem (hx : x ∈ removed S L) : x ∈ stabilizer (run S L) := by
  induction L generalizing S with
  | nil => simp [removed] at hx
  | cons g L ih =>
    rw [removed] at hx
    rw [run_cons]
    split at hx
    · next h =>
        rw [h]
        rcases List.mem_cons.mp hx with rfl | rest
        · exact stabilizerRun S L (stepEqIff.mp h)
        · exact ih rest
    · exact ih hx

theorem splitPerm (S : Finset G) (L : List G) :
    L.Perm (kept S L ++ removed S L) := by
  induction L generalizing S with
  | nil => exact .nil
  | cons g L ih =>
    rw [kept,removed]
    by_cases h : step S g = S
    · rw [if_pos h,if_pos h]
      exact List.perm_cons_append_cons g (ih S)
    · rw [if_neg h,if_neg h]
      exact (ih (step S g)).cons g

theorem splitProduct (S : Finset G) (L : List G) :
    L.prod = (kept S L).prod * (removed S L).prod := by
  simpa only [List.prod_append] using (splitPerm S L).prod_eq

theorem removedProduct (S : Finset G) (L : List G) :
    (removed S L).prod ∈ stabilizer (run S L) := by
  have all : ∀ x ∈ removed S L, x ∈ stabilizer (run S L) :=
    fun _ hx => removedMem hx
  generalize removed S L = D at all ⊢
  induction D with
  | nil => exact (stabilizer (run S L)).one_mem
  | cons x D ih =>
    rw [List.prod_cons]
    exact (stabilizer (run S L)).mul_mem (all _ (by simp))
      (ih (fun y hy => all y (List.mem_cons_of_mem _ hy)))

theorem quotientMem (S : Finset G) (L : List G) :
    L.prod / (kept S L).prod ∈ stabilizer (run S L) := by
  rw [splitProduct S L, mul_div_cancel_left]
  exact removedProduct S L

/-- Every occurrence outside the specified stabilizer, in its input order. -/
def external (T : Finset G) (L : List G) : List G :=
  L.filter fun g => decide (step T g ≠ T)

theorem memExternal : x ∈ external T L ↔ x ∈ L ∧ x ∉ stabilizer T := by
  simp [external,stepEqIff]

theorem externalKept (S : Finset G) (L : List G) :
    external (run S L) (kept S L) = external (run S L) L := by
  induction L generalizing S with
  | nil => rfl
  | cons g L ih =>
    rw [kept,run_cons]
    by_cases h : step S g = S
    · have fixed := stepEqIff.mpr (stabilizerRun S L (stepEqIff.mp h))
      rw [if_pos h,h,ih]
      simp [external,fixed]
    · rw [if_neg h]
      simpa only [external, List.filter_cons, ih] using
        congrArg (fun D => if decide (step (run (step S g) L) g ≠ run (step S g) L)
          then g::D else D) (ih (step S g))


/-- When one belongs to T, every stabilizer element already belongs
to T. This finset thus represents the entire subgroup even in an
infinite ambient group. -/
def periods (T : Finset G) : Finset G := T.filter fun g => step T g = T

theorem memPeriods (one : (1 : G) ∈ T) :
    g ∈ periods T ↔ g ∈ stabilizer T := by
  constructor
  · intro h
    exact stepEqIff.mp (Finset.mem_filter.mp h).2
  · intro hg
    exact Finset.mem_filter.mpr ⟨by simpa using translateMem hg one,stepEqIff.mpr hg⟩

theorem periodsCard (one : (1 : G) ∈ T) :
    (periods T).card = Nat.card (stabilizer T) := by
  have eq : (periods T : Set G) = (stabilizer T : Set G) := Set.ext fun _ => memPeriods one
  rw [← Set.ncard_coe_finset,eq]
  rfl

private theorem stablePeriods (one : (1 : G) ∈ T) :
    stabilizer T ≤ stabilizer (periods T) := by
  intro a ha
  change (periods T).image (a * ·) = periods T
  ext y
  constructor
  · intro hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (memPeriods one).mpr ((stabilizer T).mul_mem ha ((memPeriods one).mp hb))
  · intro hy
    exact Finset.mem_image.mpr ⟨a⁻¹*y,(memPeriods one).mpr
      ((stabilizer T).mul_mem ((stabilizer T).inv_mem ha) ((memPeriods one).mp hy)),
      mul_inv_cancel_left a y⟩

/-- Starting from all final periods does not introduce extra products. -/
theorem runPeriods (L : List G) :
    run (periods (products L)) L = products L := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,D,hD,rfl⟩ := memRun.mp hx
    exact translateMem ((memPeriods (oneMem L)).mp ha) (memProducts.mpr ⟨D,hD,rfl⟩)
  · intro hx
    obtain ⟨D,hD,rfl⟩ := memProducts.mp hx
    exact memRun.mpr ⟨1,(memPeriods (oneMem L)).mpr (stabilizer _).one_mem,D,hD,
      (one_mul _).symm⟩

private theorem keptOfStableStart (target : run S L = T)
    (stable : stabilizer T ≤ stabilizer S) : kept S L = external T L := by
  induction L generalizing S with
  | nil => rfl
  | cons g L ih =>
    rw [run_cons] at target
    rw [kept]
    by_cases h : step S g = S
    · rw [h] at target
      have fixed := stepEqIff.mpr (stabilizerRun S L (stepEqIff.mp h))
      rw [target] at fixed
      rw [if_pos h,ih target stable]
      simp [external,fixed]
    · have diff : step T g ≠ T := fun e => h (stepEqIff.mpr (stable (stepEqIff.mp e)))
      rw [if_neg h,ih target (stable.trans (stabilizerStep S g))]
      simp [external,diff]

/-- Starting with the final subgroup makes the retained list precisely
the list of occurrences outside it. -/
theorem keptPeriods (L : List G) :
    kept (periods (products L)) L = external (products L) L :=
  keptOfStableStart (runPeriods L) (stablePeriods (oneMem L))

/-- With the subgroup restored, all internal labels can be discarded. -/
theorem quotientCompression (L : List G) :
    run (periods (products L)) (external (products L) L) = products L ∧
    L.prod / (external (products L) L).prod ∈ stabilizer (products L) := by
  rw [← keptPeriods L]
  have ratio := quotientMem (periods (products L)) L
  rw [runPeriods] at ratio
  exact ⟨(runKept _ _).trans (runPeriods L),ratio⟩

/-- A strict increase between two sets invariant under K contains
a full translate of K in its difference. -/
private theorem jump (stable : stabilizer T ≤ stabilizer S) (strict : step S g ≠ S) :
    S.card + (periods T).card ≤ (step S g).card := by
  have sub := subsetStep S g
  obtain ⟨z,hz,nz⟩ := Finset.exists_of_ssubset (show S ⊂ step S g from
    ⟨sub,fun rev => strict (Finset.Subset.antisymm rev sub)⟩)
  have cover : (periods T).image (· * z) ⊆ step S g \ S := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    have p := stable (stepEqIff.mp (Finset.mem_filter.mp ha).2)
    apply Finset.mem_sdiff.mpr
    refine ⟨translateMem (stabilizerStep S g p) hz,fun bad => nz ?_⟩
    simpa using translateMem ((stabilizer S).inv_mem p) bad
  have size := Finset.card_le_card cover
  rw [Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h),
    Finset.card_sdiff_of_subset sub] at size
  have := Finset.card_le_card sub
  omega

private theorem externalSteps (target : run S L = T)
    (stable : stabilizer T ≤ stabilizer S) :
    S.card + (external T L).length * (periods T).card ≤ T.card := by
  induction L generalizing S with
  | nil => simp [external, ← target]
  | cons g L ih =>
    rw [run_cons] at target
    have bound := ih target (stable.trans (stabilizerStep S g))
    by_cases h : step T g = T
    · have sub := Finset.card_le_card (subsetStep S g)
      have same : external T (g::L) = external T L := by simp [external,h]
      rw [same]
      omega
    · have strict : step S g ≠ S := by
        intro fix
        have p := stabilizerRun (step S g) L (stabilizerStep S g (stepEqIff.mp fix))
        rw [target] at p
        exact h (stepEqIff.mpr p)
      have add := jump stable strict
      have same : external T (g::L) = g :: external T L := by simp [external,h]
      rw [same, List.length_cons, Nat.succ_mul]
      omega

/-- The quotient bound, in multiplicative form with no division. -/
theorem externalCard (L : List G) :
    ((external (products L) L).length + 1) * (periods (products L)).card ≤
      (products L).card := by
  rw [Nat.succ_mul,Nat.add_comm]
  exact externalSteps (runPeriods L) (stablePeriods (oneMem L))

/-- Every occurrence outside the final stabilizer costs at least one
new coset in the subset-product set. -/
theorem externalLength (L : List G) :
    (external (products L) L).length ≤
      (products L).card / Nat.card (stabilizer (products L)) - 1 := by
  have pos : 0 < (periods (products L)).card := Finset.card_pos.mpr
    ⟨1,(memPeriods (oneMem L)).mpr (stabilizer _).one_mem⟩
  have bound := (Nat.le_div_iff_mul_le pos).mpr (externalCard L)
  rw [periodsCard (oneMem L)] at bound
  omega

/-- Compression from the identity, with the ordered sublist, exact
product-set equality, and the period of the discarded total product. -/
theorem compression (L : List G) :
    (kept {1} L).Sublist L ∧ products (kept {1} L) = products L ∧
    (kept {1} L).length ≤ (products L).card-1 ∧
    (∀ x ∈ removed {1} L, x ∈ stabilizer (products L)) ∧
    L.prod / (kept {1} L).prod ∈ stabilizer (products L) ∧
    external (products L) (kept {1} L) = external (products L) L := by
  refine ⟨keptSublist _ _, runKept _ _, ?_, fun _ hx => removedMem hx,
    quotientMem _ _, externalKept _ _⟩
  have bound := keptLength {1} L
  rw [Finset.card_singleton] at bound
  unfold products
  omega

end ErdosStraus.PeriodCompression
