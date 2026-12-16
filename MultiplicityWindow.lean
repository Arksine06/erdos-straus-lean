import QuotientHit

/-!
# Signed ratios of repeated factors and one remaining block

In the compressed model we use w occurrences of g and one occurrence
of h = f/g^w. Each occurrence may be used in either direction or
omitted. The exact avoidance criterion applies to this model only.
Splitting the last block further can create additional ratios.
-/

namespace ErdosStraus.MultiplicityWindow

open ErdosStraus.QuotientHit ErdosStraus.Upstream

section Window

variable {G : Type*} [CommGroup G] {f g x y z : G} {w : ℕ} {C : Set G}

/-- The possible ratios of two subproducts of w equal labels. -/
def Repeated (g : G) (w : ℕ) (z : G) : Prop :=
  ∃ a ≤ w, ∃ b ≤ w, z = g^a/g^b

/-- One further block with its two possible signs. -/
def Signed (h z : G) : Prop := z = 1 ∨ z = h ∨ z = h⁻¹

/-- The entire signed ratio set after merging the remaining factors. -/
def Reachable (f g : G) (w : ℕ) (z : G) : Prop :=
  ∃ u v, Repeated g w u ∧ Signed (f/g^w) v ∧ z = u*v

/-- The short list to test against an inverse-closed target set. -/
def Window (f g : G) (w : ℕ) (z : G) : Prop :=
  (∃ j ≤ w, z = g^j) ∨ (∃ j ≤ 2*w, z = f/g^j)

def Pass (C : Set G) (f g : G) (w : ℕ) : Prop :=
  (∀ j ≤ w, g^j ∉ C) ∧ (∀ j ≤ 2*w, f/g^j ∉ C)

def Symmetric (C : Set G) : Prop := ∀ z ∈ C, z⁻¹ ∈ C

theorem repeatedIff :
    Repeated g w z ↔ ∃ j ≤ w, z = g^j ∨ z = (g^j)⁻¹ := by
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rcases le_total b a with le | le
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
      exact ⟨j,by omega,Or.inl (by rw [pow_add,mul_div_cancel_left])⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
      exact ⟨j,by omega,Or.inr (by rw [pow_add]; simp)⟩
  rintro ⟨j,hj,h|h⟩
  · exact ⟨j,hj,0,by omega,by simp [h]⟩
  · exact ⟨0,by omega,j,hj,by simp [h]⟩

theorem reachableInv (h : Reachable f g w z) : Reachable f g w z⁻¹ := by
  obtain ⟨u,v,⟨a,ha,b,hb,rfl⟩,sign,rfl⟩ := h
  refine ⟨g^b/g^a,v⁻¹,⟨b,hb,a,ha,rfl⟩,?_,by simp [mul_comm]⟩
  rcases sign with h|h|h <;> simp [Signed,h]

private theorem shift {a b : ℕ} (ha : a ≤ w) :
    g^a/g^b*(f/g^w) = f/g^(w-a+b) := by
  have eq : g^w = g^(w-a)*g^a := by rw [← pow_add,Nat.sub_add_cancel ha]
  rw [eq,pow_add,div_mul_div_comm,mul_comm (g^a) f,← mul_assoc,
    mul_div_mul_right_eq_div,mul_comm (g^b)]

/-- Every index up to 2w is genuinely attained. If j exceeds w,
the excess occurrences are used with the opposite sign. -/
theorem windowReachable (h : Window f g w z) : Reachable f g w z := by
  rcases h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact ⟨g^j,1,repeatedIff.mpr ⟨j,hj,Or.inl rfl⟩,Or.inl rfl,by simp⟩
  refine ⟨g^(w-j)/g^(j-w),f/g^w,⟨w-j,by omega,j-w,by omega,rfl⟩,
    Or.inr (Or.inl rfl),?_⟩
  rw [shift (Nat.sub_le w j),show w-(w-j)+(j-w) = j by omega]

/-- Exact even in the presence of coincidences between powers. -/
theorem reachableIff :
    Reachable f g w z ↔ Window f g w z ∨ Window f g w z⁻¹ := by
  constructor
  · rintro ⟨u,v,ru,sv,rfl⟩
    rcases sv with rfl|rfl|rfl
    · rw [mul_one]
      obtain ⟨j,hj,rfl|rfl⟩ := repeatedIff.mp ru
      · exact Or.inl (Or.inl ⟨j,hj,rfl⟩)
      · exact Or.inr (Or.inl ⟨j,hj,inv_inv _⟩)
    · obtain ⟨a,ha,b,hb,rfl⟩ := ru
      exact Or.inl (Or.inr ⟨w-a+b,by omega,shift ha⟩)
    · obtain ⟨a,ha,b,hb,rfl⟩ := ru
      refine Or.inr (Or.inr ⟨w-b+a,by omega,?_⟩)
      simpa only [mul_inv,inv_inv,inv_div] using (shift (f := f) (g := g) (b := a) hb)
  rintro (h|h)
  · exact windowReachable h
  · simpa using reachableInv (windowReachable h)

/-- Avoiding all compressed ratios is equivalent to the two short
tests if membership in C is invariant under inversion. -/
theorem avoidanceIff (sym : Symmetric C) :
    (∀ z, Reachable f g w z → z ∉ C) ↔ Pass C f g w := by
  constructor
  · intro avoid
    exact ⟨fun j hj => avoid _ (windowReachable (Or.inl ⟨j,hj,rfl⟩)),
      fun j hj => avoid _ (windowReachable (Or.inr ⟨j,hj,rfl⟩))⟩
  intro pass z reach hit
  have miss (u : G) (hu : Window f g w u) : u ∉ C := by
    rcases hu with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · exact pass.1 j hj
    · exact pass.2 j hj
  rcases reachableIff.mp reach with h|h
  · exact miss _ h hit
  · exact miss _ h (sym _ hit)

/-- The total f is fixed when the last block absorbs more copies.
Consequently all smaller multiplicity tests follow from the largest. -/
theorem passSmaller {v : ℕ} (pass : Pass C f g w) (le : v ≤ w) :
    Pass C f g v :=
  ⟨fun j hj => pass.1 j (hj.trans le), fun j hj => pass.2 j (by omega)⟩

/-- Move x from the unused stock to the reserve. -/
def Down (C : Set G) (x : G) : Set G := {z | z ∈ C ∨ x*z ∈ C ∨ z/x ∈ C}

theorem symmetricDown (sym : Symmetric C) (x : G) : Symmetric (Down C x) := by
  intro z hz
  rcases hz with hz|hz|hz
  · exact Or.inl (sym _ hz)
  · refine Or.inr (Or.inr ?_)
    simpa only [mul_inv,div_eq_mul_inv,mul_comm] using sym _ hz
  · have h := sym _ hz
    rw [inv_div] at h
    exact Or.inr (Or.inl (by rwa [← div_eq_mul_inv]))

/-- For one copy there are at most five entries, including 1 and f. -/
theorem passOne :
    Pass C f x 1 ↔ 1 ∉ C ∧ x ∉ C ∧ f ∉ C ∧ f/x ∉ C ∧ f/x^2 ∉ C := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by simpa using a 0 (by decide),by simpa using a 1 (by decide),
      by simpa using b 0 (by decide),by simpa using b 1 (by decide),b 2 (by decide)⟩
  rintro ⟨a,b,c,d,e⟩
  constructor
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [a,b]
  · intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp [c,d,e]

/-- New tests after the two single-copy tests have passed. -/
def Six (C : Set G) (f x y : G) : Prop :=
  x*y ∉ C ∧ y/x ∉ C ∧ f/(x*y) ∉ C ∧ f/(x^2*y) ∉ C ∧
    f/(x*y^2) ∉ C ∧ f/(x^2*y^2) ∉ C

/-- Keeping x in the reserve and testing y against the new target
amounts to exactly the six extra checks for x, y and f/(xy). -/
theorem passDownIff (sym : Symmetric C) (hx : Pass C f x 1) (hy : Pass C f y 1) :
    Pass (Down C x) (f/x) y 1 ↔ Six C f x y := by
  obtain ⟨one,mx,_,fx,xx⟩ := passOne.mp hx
  obtain ⟨_,my,mf,fy,yy⟩ := passOne.mp hy
  have inv : x⁻¹ ∉ C := fun h => mx (by simpa using sym _ h)
  have base : 1 ∉ Down C x := by simp [Down,one,mx,inv]
  have old : f/x ∉ Down C x := by
    simp only [Down, Set.mem_ofPred_eq, ← mul_div_assoc, mul_div_cancel_left,
      div_div, ← pow_two]
    simp [fx,mf,xx]
  have pair (t : G) (ht : f/t ∉ C) :
      f/x/t ∉ Down C x ↔ f/(x*t) ∉ C ∧ f/(x^2*t) ∉ C := by
    have eq : x*(f/x/t) = f/t := by rw [← mul_div_assoc,← mul_div_assoc,mul_div_cancel_left]
    have eq' : f/x/t/x = f/(x^2*t) := by rw [div_div,div_div,pow_two,mul_assoc,mul_comm t]
    simp only [Down, Set.mem_ofPred_eq,eq,eq',not_or,ht,not_false_eq_true,true_and]
    rw [div_div]
  have single : y ∉ Down C x ↔ x*y ∉ C ∧ y/x ∉ C := by simp [Down,my]
  rw [passOne,single,pair y fy,pair (y^2) yy]
  simp only [Six,base,old,not_false_eq_true,true_and,and_assoc]

/-- At any multiplicity the update exactly accounts for using x
with one sign, the other sign, or neither. -/
theorem downIff (sym : Symmetric C) :
    (∀ u, Reachable (f/x) y w u → ∀ v, Signed x v → u*v ∉ C) ↔
      Pass (Down C x) (f/x) y w := by
  rw [← avoidanceIff (symmetricDown sym x)]
  constructor
  · intro avoid u hu hit
    rcases hit with h | h | h
    · exact avoid _ hu 1 (Or.inl rfl) (by simpa using h)
    · exact avoid _ hu x (Or.inr (Or.inl rfl)) (by rwa [mul_comm])
    · exact avoid _ hu x⁻¹ (Or.inr (Or.inr rfl)) (by rwa [← div_eq_mul_inv])
  intro avoid u hu v hv hit
  apply avoid _ hu
  rcases hv with rfl|rfl|rfl
  · exact Or.inl (by simpa using hit)
  · exact Or.inr (Or.inl (by rwa [mul_comm]))
  · exact Or.inr (Or.inr (by rwa [div_eq_mul_inv]))

theorem threeBlocksIff (sym : Symmetric C) (hx : Pass C f x 1) (hy : Pass C f y 1) :
    (∀ u, Reachable (f/x) y 1 u → ∀ v, Signed x v → u*v ∉ C) ↔ Six C f x y :=
  (downIff sym).trans (passDownIff sym hx hy)

end Window

section Actual

variable {G : Type*} [CommGroup G] {s : ℕ} {π : (ZMod s)ˣ →* G}
variable {f g x y z : G} {C : Set G} {H B D N p W : ℕ}

/-- Actual divisors in one block realize the given quotient label. -/
def Projected (π : (ZMod s)ˣ →* G) (B : ℕ) (x : G) : Prop :=
  ∃ u : (ZMod s)ˣ, Ratio B u ∧ π u = x

/-- The reserve can supply the complementary ratio for every lift of
a label in C. It does not have to supply it outside C. -/
def Covers (π : (ZMod s)ˣ →* G) (D : ℕ) (C : Set G) : Prop :=
  ∀ u : (ZMod s)ˣ, π u ∈ C → Ratio D ((-1)/u)

private theorem ratioOne (B : ℕ) : Ratio B (1 : (ZMod s)ˣ) := by
  have rep : Represented B (1 : (ZMod s)ˣ) := ⟨1,one_dvd _,by simp⟩
  exact ⟨1,1,rep,rep,by simp⟩

private theorem ratioInv {u : (ZMod s)ˣ} (h : Ratio B u) : Ratio B u⁻¹ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha,by simp⟩

theorem projectedOne (π : (ZMod s)ˣ →* G) (B : ℕ) : Projected π B 1 :=
  ⟨1,ratioOne _,map_one π⟩

theorem projectedInv (h : Projected π H x) : Projected π H x⁻¹ := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u⁻¹,ratioInv hu,map_inv π _⟩

theorem projectedMul (a : Projected π B x) (b : Projected π H y) :
    Projected π (B*H) (x*y) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨u*v,ratioMul hu hv,map_mul π _ _⟩

/-- Moving one independent occurrence into the reserve is valid
even if several distinct units have the same projected label. -/
theorem coversDown (cover : Covers π D C) (supply : Projected π H x) :
    Covers π (D*H) (Down C x) := by
  obtain ⟨v,hv,rfl⟩ := supply
  intro u hit
  rcases hit with hit|hit|hit
  · simpa using ratioMul (cover _ hit) (ratioOne H)
  · have mem : π (u*v) ∈ C := by rwa [map_mul,mul_comm]
    have paired := ratioMul (cover _ mem) hv
    rwa [div_mul_eq_div_div,div_mul_cancel] at paired
  · have mem : π (u*v⁻¹) ∈ C := by rwa [map_mul,map_inv,← div_eq_mul_inv]
    have paired := ratioMul (cover _ mem) (ratioInv hv)
    rwa [div_mul_eq_div_div,div_mul_cancel] at paired

variable {ι : Type*}

/-- Equal labels need not be equal integers. Each index is a
separate block in the product of actual factor budgets. -/
theorem powerSupply (S : Finset ι) (stock : ι → ℕ)
    (copies : ∀ i ∈ S, Projected π (stock i) g) {j : ℕ} (hj : j ≤ S.card) :
    Projected π (∏ i ∈ S, stock i) (g^j) := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    have eq : j = 0 := by simpa using hj
    rw [eq,pow_zero]
    exact projectedOne _ _
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hj
    rw [Finset.prod_insert hi]
    cases j with
    | zero => rw [pow_zero]; exact projectedOne _ _
    | succ j =>
      rw [pow_succ']
      exact projectedMul (copies _ (by simp))
        (ih (fun t ht => copies t (Finset.mem_insert_of_mem ht)) (by omega))

/-- Lift every compressed ratio back to its actual factors. -/
theorem liftReachable (S : Finset ι) (stock : ι → ℕ)
    (copies : ∀ i ∈ S, Projected π (stock i) g)
    (rest : Projected π H (f/g^S.card)) (hz : Reachable f g S.card z) :
    Projected π ((∏ i ∈ S, stock i)*H) z := by
  obtain ⟨u,v,ru,sv,rfl⟩ := hz
  apply projectedMul
  · obtain ⟨j,hj,rfl|rfl⟩ := repeatedIff.mp ru
    · exact powerSupply S stock copies hj
    · exact projectedInv (powerSupply S stock copies hj)
  · rcases sv with rfl|rfl|rfl
    · exact projectedOne _ _
    · exact rest
    · exact projectedInv rest

theorem orderedOfProjected (hp : p.Prime) (res : p % 4 = 1) (row : Row p s W N)
    (budget : D*B ∣ N) (cover : Covers π D C) (actual : Projected π B x)
    (hit : x ∈ C) : OrderedTarget p := by
  obtain ⟨u,hu,rfl⟩ := actual
  have both := ratioMul (cover _ hit) hu
  rw [div_mul_cancel] at both
  exact orderedOfPair hp res row (divisorPair budget both)

/-- The two finite tests are necessary for a counterexample to the
ordered target. This implication does not require inverse closure. -/
theorem passOfFailure (hp : p.Prime) (res : p % 4 = 1) (row : Row p s W N)
    (S : Finset ι) (stock : ι → ℕ) (budget : D*((∏ i ∈ S, stock i)*H) ∣ N)
    (cover : Covers π D C) (copies : ∀ i ∈ S, Projected π (stock i) g)
    (rest : Projected π H (f/g^S.card)) (fail : ¬ OrderedTarget p) :
    Pass C f g S.card := by
  have miss (z : G) (hz : Window f g S.card z) : z ∉ C :=
    fun hit => fail (orderedOfProjected hp res row budget cover
      (liftReachable S stock copies rest (windowReachable hz)) hit)
  exact ⟨fun j hj => miss _ (Or.inl ⟨j,hj,rfl⟩),fun j hj => miss _ (Or.inr ⟨j,hj,rfl⟩)⟩

/-- A hit anywhere in the two windows gives strictly increasing
denominators, with actual occurrences charged to their own blocks. -/
theorem orderedOfWindow (hp : p.Prime) (res : p % 4 = 1) (row : Row p s W N)
    (S : Finset ι) (stock : ι → ℕ) (budget : D*((∏ i ∈ S, stock i)*H) ∣ N)
    (cover : Covers π D C) (copies : ∀ i ∈ S, Projected π (stock i) g)
    (rest : Projected π H (f/g^S.card)) (test : ¬Pass C f g S.card) :
    OrderedTarget p := by
  by_contra fail
  exact test (passOfFailure hp res row S stock budget cover copies rest fail)

/-- After both earlier tests, failure of one of the six new checks
gives a genuine solution from the three blocks together. -/
theorem orderedOfSix {A : ℕ} (hp : p.Prime) (res : p % 4 = 1) (row : Row p s W N)
    (budget : D*A*(B*H) ∣ N) (sym : Symmetric C) (cover : Covers π D C)
    (one : Projected π A x) (two : Projected π B y)
    (rest : Projected π H (f/(x*y))) (hx : Pass C f x 1) (hy : Pass C f y 1)
    (test : ¬Six C f x y) : OrderedTarget p := by
  apply orderedOfWindow (f := f/x) (g := y) (H := H) hp res row
    ({()} : Finset Unit) (fun _ => B) _ (coversDown cover one) (fun _ _ => two)
  · simpa only [Finset.card_singleton,pow_one,div_div] using rest
  · rw [Finset.card_singleton,passDownIff sym hx hy]
    exact test
  · simpa using budget

end Actual

end ErdosStraus.MultiplicityWindow
