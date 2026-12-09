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

namespace ErdosStraus.DivisorBlock

open scoped Pointwise

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Products of subsequences, with one list entry per available occurrence. -/
def subproducts : List G → Finset G
  | [] => {1}
  | g :: tail => subproducts tail ∪ g • subproducts tail

/-- A period of the current set persists on adjoining another occurrence. -/
theorem periodPersists {s : Finset G} {a g : G} (period : g • s = s) :
    g • (s ∪ a • s) = s ∪ a • s := by
  rw [Finset.smul_finset_union, smul_comm g a s, period]

/-- Taking residue classes commutes with taking all the bounded products. -/
theorem imageSubproducts {K : Type*} [CommGroup K] [DecidableEq K]
    (f : G →* K) (steps : List G) :
    (subproducts steps).image f = subproducts (steps.map f) := by
  induction steps with
  | nil => simp [subproducts]
  | cons a tail ih =>
    simp only [List.map_cons, subproducts, Finset.image_union, Finset.image_smul_distrib, ih]

/-- Mark any steps that fail to stabilize the final set. Each marked
occurrence gives at least one new residue, including repeated steps. -/
theorem countMovingSteps (steps : List G) (mark : G → Bool)
    (moves : ∀ g, mark g = true → g • subproducts steps ≠ subproducts steps) :
    steps.countP mark + 1 ≤ (subproducts steps).card := by
  induction steps with
  | nil => simp [subproducts]
  | cons a tail ih =>
    have tailMoves (g) (marked : mark g = true) :
        g • subproducts tail ≠ subproducts tail :=
      fun period => moves g marked (periodPersists period)
    have previous := ih tailMoves
    have contained : subproducts tail ⊆ subproducts (a :: tail) := Finset.subset_union_left
    by_cases marked : mark a = true
    · have strict : subproducts tail ⊂ subproducts (a :: tail) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨contained, ?_⟩
        intro equal
        have inside : a • subproducts tail ⊆ subproducts tail := by
          calc a • subproducts tail ⊆ subproducts (a :: tail) := Finset.subset_union_right
               _ = subproducts tail := equal.symm
        exact tailMoves a marked (Finset.eq_of_subset_of_card_le inside
          (Finset.card_smul_finset a (subproducts tail)).ge)
      have growth := Finset.card_lt_card strict
      rw [List.countP_cons_of_pos marked]
      omega
    · simpa [List.countP_cons_of_neg marked] using previous.trans (Finset.card_le_card contained)

/-- In an aperiodic finite quotient of size k, a missing target permits
at most k - 2 nonidentity occurrences in the full list of factors. -/
theorem missingTargetStepBound [Fintype G] (steps : List G) {t : G}
    (aperiodic : ∀ g : G, g ≠ 1 → g • subproducts steps ≠ subproducts steps)
    (missing : t ∉ subproducts steps) :
    steps.countP (fun g => decide (g ≠ 1)) + 2 ≤ Fintype.card G := by
  have growth := countMovingSteps steps (fun g => decide (g ≠ 1))
    (fun g test => aperiodic g (of_decide_eq_true test))
  have bound := Finset.card_lt_univ_of_notMem missing
  omega

/-- For the original product set, use its own stabilizer. Missing any one
target bounds the number of occurrences outside it by the index minus two. -/
theorem missingTargetStabilizerBound [Finite G] (steps : List G) {t : G}
    (missing : t ∉ subproducts steps) :
    steps.countP (fun g => decide (g • subproducts steps ≠ subproducts steps)) + 2 ≤
      Nat.card (G ⧸ MulAction.stabilizer G (subproducts steps : Set G)) := by
  classical
  let s : Set G := subproducts steps
  let J := MulAction.stabilizer G s
  let Q := G ⧸ J
  let f : G →* Q := QuotientGroup.mk' J
  let : Fintype Q := Fintype.ofFinite Q
  have image : (subproducts (steps.map f) : Set Q) = f '' s := by
    rw [← imageSubproducts, Finset.coe_image]
  have noPeriods (g : Q) (hg : g ≠ 1) :
      g • subproducts (steps.map f) ≠ subproducts (steps.map f) := by
    intro fixed
    have h : g ∈ MulAction.stabilizer Q (f '' s) := by
      rw [← image, MulAction.stabilizer_coe_finset]
      exact MulAction.mem_stabilizer_iff.mpr fixed
    have trivial : MulAction.stabilizer Q (f '' s) = ⊥ :=
      MulAction.stabilizer_image_coe_quotient s
    rw [trivial] at h
    exact hg h
  have absent : f t ∉ subproducts (steps.map f) := by
    intro ht
    have h : t ∈ f ⁻¹' (f '' s) := image ▸ ht
    have full : f ⁻¹' (f '' s) = s :=
      (QuotientGroup.preimage_image_coe J s).trans (MulAction.stabilizer_mul_self s)
    rw [full] at h
    exact missing h
  have bound := missingTargetStepBound (steps.map f) noPeriods absent
  have translate (g : G) : f g = 1 ↔ g • subproducts steps = subproducts steps := by
    change (g : G ⧸ J) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    change g ∈ MulAction.stabilizer G (subproducts steps : Set G) ↔ _
    rw [MulAction.stabilizer_coe_finset, MulAction.mem_stabilizer_iff]
  rw [List.countP_map] at bound
  change _ ≤ Nat.card Q
  rw [Nat.card_eq_fintype_card]
  simpa only [Function.comp_def, ne_eq, translate] using bound

end ErdosStraus.DivisorBlock
