import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel

open scoped Pointwise
open Finset
namespace ErdosStraus.SignedGrowth
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Ordinary subset sums after one more entry. -/
def extend (P : Finset G) (c : G) : Finset G := P ∪ P.image (· + c)

/-- For a finite set forward closure under translation implies equality. -/
def Period (D : Finset G) (c : G) : Prop := ∀ u ∈ D, u + c ∈ D

def Aperiodic (D : Finset G) : Prop := ∀ c, Period D c → c = 0

/-- Not contained in a single coset of the specified cyclic subgroup. -/
def Wide (P : Finset G) (c : G) : Prop :=
  ∀ x : G, ∃ w ∈ P, w - x ∉ AddSubgroup.zmultiples c

variable {P D : Finset G} {c u z : G}

theorem period_iff : Period D c ↔ D.image (· + c) = D := by
  constructor
  · intro h
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact h w hw
    · exact (card_image_of_injective D (add_left_injective c)).ge
  · intro h w hw
    exact h ▸ mem_image_of_mem (fun t => t + c) hw

theorem backward (h : Period D c) (hu : u ∈ D) : u - c ∈ D := by
  obtain ⟨v, hv, he⟩ := mem_image.mp (show u ∈ D.image (· + c) by
    rw [period_iff.mp h]; exact hu)
  rw [← he, add_sub_cancel_right]
  exact hv

theorem orbit (h : Period D c) (hu : u ∈ D) (hz : z ∈ AddSubgroup.zmultiples c) :
    u + z ∈ D := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  clear hz
  induction k using Int.induction_on with
  | zero => simpa
  | succ i ih =>
    rw [add_zsmul, one_zsmul, ← add_assoc]
    exact h _ ih
  | pred i ih =>
    rw [sub_zsmul, one_zsmul, ← add_assoc, ← sub_eq_add_neg]
    exact backward h ih

/-- Except for the coset of x, all occupied cosets are full. -/
theorem outside (x : G) (hx : ∀ a ∈ P, a ≠ x → a + c ∈ P) :
    ∀ w ∈ P, w - x ∉ AddSubgroup.zmultiples c →
      ∀ t ∈ AddSubgroup.zmultiples c, w + t ∈ P := by
  classical
  let H := AddSubgroup.zmultiples c
  let T := P.filter fun w => w - x ∉ H
  have hp : Period T c := by
    intro a ha
    obtain ⟨ha, hn⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨hx a ha ?_, ?_⟩
    · intro he
      apply hn
      rw [he, sub_self]
      exact H.zero_mem
    · intro h
      apply hn
      have e := H.sub_mem h (AddSubgroup.mem_zmultiples c)
      rwa [show a + c - x - c = a - x by abel] at e
  intro w hw hn t ht
  exact (mem_filter.mp (orbit hp (show w ∈ T from mem_filter.mpr ⟨hw, hn⟩) ht)).1

theorem subset_extend (P : Finset G) (c : G) : P ⊆ extend P c := subset_union_left

theorem mem_extend {a : G} : a ∈ extend P c ↔ a ∈ P ∨ ∃ w ∈ P, w + c = a := by
  simp only [extend, mem_union, mem_image]

/-- If the ordinary set gains at most one point, its difference set has period c
unless the ordinary set is contained in one c-coset. -/
theorem small_growth_period (hw : Wide P c) (hs : (extend P c).card ≤ P.card + 1) :
    Period (P - P) c := by
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hu
  by_cases hc : x + c ∈ P
  · exact mem_sub.mpr ⟨x + c, hc, y, hy, by abel⟩
  have small : (extend P c \ P).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card (subset_extend P c)
    omega
  have unique : ∀ a ∈ P, a ≠ x → a + c ∈ P := by
    intro a ha hn
    by_contra hh
    have out : ∀ b ∈ P, b + c ∉ P → b + c ∈ extend P c \ P :=
      fun b hb h => mem_sdiff.mpr ⟨mem_extend.mpr (.inr ⟨b, hb, rfl⟩), h⟩
    exact hn (add_right_cancel (card_le_one.mp small _ (out a ha hh) _ (out x hx hc)))
  have full := outside x unique
  have hcH := AddSubgroup.mem_zmultiples c
  by_cases h : y - x ∈ AddSubgroup.zmultiples c
  · obtain ⟨w, hwP, hn⟩ := hw x
    have hd := (AddSubgroup.zmultiples c).add_mem
      ((AddSubgroup.zmultiples c).neg_mem h) hcH
    exact mem_sub.mpr ⟨_, full w hwP hn _ hd, w, hwP, by abel⟩
  · exact mem_sub.mpr ⟨x, hx, _, full y hy h _ ((AddSubgroup.zmultiples c).neg_mem hcH),
      by abel⟩

theorem grow_two (hw : Wide P c) (ha : Aperiodic (P - P)) (hc : c ≠ 0) :
    P.card + 2 ≤ (extend P c).card := by
  by_contra h
  exact hc (ha c (small_growth_period hw (by omega)))

theorem mem_extend_iff {a : G} :
    a ∈ extend P c ↔ ∃ w ∈ P, ∃ e : G, (e = 0 ∨ e = c) ∧ w + e = a := by
  rw [mem_extend]
  constructor
  · rintro (h | ⟨w, hw, he⟩)
    · exact ⟨a, h, 0, .inl rfl, add_zero a⟩
    · exact ⟨w, hw, c, .inr rfl, he⟩
  · rintro ⟨w, hw, e, (rfl | rfl), rfl⟩
    · exact .inl (by simpa)
    · exact .inr ⟨w, hw, rfl⟩

theorem period_pass {t : G} (h : Period (P - P) t) (c : G) :
    Period (extend P c - extend P c) t := by
  intro u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hu
  obtain ⟨x, hx, e, he, rfl⟩ := mem_extend_iff.mp ha
  obtain ⟨y, hy, f, hf, rfl⟩ := mem_extend_iff.mp hb
  obtain ⟨v, hv, w, hw, hwv⟩ := mem_sub.mp (h (x-y) (mem_sub.mpr ⟨x,hx,y,hy,rfl⟩))
  refine mem_sub.mpr ⟨v+e, mem_extend_iff.mpr ⟨v,hv,e,he,rfl⟩,
    w+f, mem_extend_iff.mpr ⟨w,hw,f,hf,rfl⟩, ?_⟩
  rw [show v + e - (w + f) = v - w + (e - f) by abel, hwv]
  abel

def expand (P : Finset G) : List G → Finset G
  | [] => P
  | c :: cs => expand (extend P c) cs

theorem prior {cs : List G} (ha : Aperiodic (expand P cs - expand P cs)) :
    Aperiodic (P - P) := by
  induction cs generalizing P with
  | nil => exact ha
  | cons c cs ih =>
    intro t ht
    exact ih (P := extend P c) ha t (period_pass ht c)

theorem iterate_growth {cs : List G} (hw : ∀ c : G, Wide P c) (hn : ∀ c ∈ cs, c ≠ 0)
    (ha : Aperiodic (expand P cs - expand P cs)) :
    P.card + 2 * cs.length ≤ (expand P cs).card := by
  induction cs generalizing P with
  | nil => simp [expand]
  | cons c cs ih =>
    have he := grow_two (hw c) (prior ha) (hn c (by simp))
    have wide : ∀ t : G, Wide (extend P c) t := by
      intro t x
      obtain ⟨w, h, h'⟩ := hw t x
      exact ⟨w, subset_extend P c h, h'⟩
    have htail := ih wide (fun t ht => hn t (List.mem_cons_of_mem _ ht)) ha
    rw [List.length_cons, expand]
    omega

theorem upper [Fintype G] {t : G} (ht : t ∉ P - P) :
    2 * P.card ≤ Fintype.card G := by
  have hd : Disjoint P (P.image (· + t)) := by
    apply disjoint_left.mpr
    intro x hx hh
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hh
    exact ht (mem_sub.mpr ⟨_, hx, w, hw, by abel⟩)
  have h := card_le_univ (P ∪ P.image (· + t))
  rw [card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective t),
    ← two_mul] at h
  exact h

theorem upper_aperiodic [Fintype G] [Nontrivial G] (ha : Aperiodic (P - P)) :
    2 * P.card ≤ Fintype.card G := by
  by_contra h
  obtain ⟨c, hc⟩ := exists_ne (0 : G)
  apply hc
  apply ha
  intro u _
  by_contra ht
  exact h (upper ht)

/-- A pair that cannot fit into any common cyclic subgroup. -/
def Independent (a b : G) : Prop :=
  ∀ t : G, ¬(a ∈ AddSubgroup.zmultiples t ∧ b ∈ AddSubgroup.zmultiples t)

def square (a b : G) : Finset G := extend (extend {0} a) b

variable {a b : G}

theorem square_eq (a b : G) : square a b = {0, a, b, a + b} := by
  ext x
  simp [square, mem_extend, eq_comm]
  tauto

theorem four (hi : Independent a b) : (square a b).card = 4 := by
  have hna : a ≠ 0 := by
    intro h
    exact hi b ⟨by rw [h]; exact (AddSubgroup.zmultiples b).zero_mem,
      AddSubgroup.mem_zmultiples b⟩
  have hnb : b ≠ 0 := by
    intro h
    exact hi a ⟨AddSubgroup.mem_zmultiples a, by rw [h]; exact (AddSubgroup.zmultiples a).zero_mem⟩
  have hne : a ≠ b := by
    intro h
    exact hi a ⟨AddSubgroup.mem_zmultiples a, h ▸ AddSubgroup.mem_zmultiples a⟩
  have hn : a + b ≠ 0 := by
    intro h
    exact hi b ⟨by rw [eq_neg_of_add_eq_zero_left h]
                   exact (AddSubgroup.zmultiples b).neg_mem (AddSubgroup.mem_zmultiples b),
      AddSubgroup.mem_zmultiples b⟩
  rw [square_eq, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_singleton]
  · simp [hna]
  · simp [hne, hnb]
  · simp [Ne.symm hna, Ne.symm hnb, Ne.symm hn]

theorem square_wide (hi : Independent a b) (c : G) : Wide (square a b) c := by
  intro x
  by_contra hn
  have h : ∀ w ∈ square a b, w - x ∈ AddSubgroup.zmultiples c := by
    intro w hw
    by_contra h'
    exact hn ⟨w, hw, h'⟩
  have both : ∀ w ∈ square a b, w ∈ AddSubgroup.zmultiples c := by
    intro w hw
    have := (AddSubgroup.zmultiples c).sub_mem (h w hw) (h 0 (by simp [square_eq]))
    rwa [show w - x - (0 - x) = w by abel] at this
  exact hi c ⟨both a (by simp [square_eq]), both b (by simp [square_eq])⟩

/-- Signed expansion with choices 0, c, -c, independently for each occurrence. -/
def signed (S : Finset G) : List G → Finset G
  | [] => S
  | c :: cs => signed (S + {0, c, -c}) cs

theorem diff_extend (P : Finset G) (c : G) :
    extend P c - extend P c = (P - P) + {0, c, -c} := by
  ext u
  constructor
  · intro h
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_sub.mp h
    obtain ⟨x, hx, e, he, rfl⟩ := mem_extend_iff.mp hv
    obtain ⟨y, hy, f, hf, rfl⟩ := mem_extend_iff.mp hw
    refine mem_add.mpr ⟨x-y, mem_sub.mpr ⟨x,hx,y,hy,rfl⟩, e-f, ?_, by abel⟩
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp
  · intro h
    obtain ⟨d, hd, t, ht, rfl⟩ := mem_add.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
    have ex := subset_extend P c hx
    have ey := subset_extend P c hy
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact mem_sub.mpr ⟨x,ex,y,ey, by abel⟩
    · exact mem_sub.mpr ⟨x+t,mem_extend.mpr (.inr ⟨x,hx,rfl⟩),y,ey, by abel⟩
    · exact mem_sub.mpr ⟨x,ex,y+c,mem_extend.mpr (.inr ⟨y,hy,rfl⟩), by abel⟩

theorem diff_expand (P : Finset G) (cs : List G) :
    expand P cs - expand P cs = signed (P - P) cs := by
  induction cs generalizing P with
  | nil => rfl
  | cons c cs ih =>
    rw [expand, ih, diff_extend, signed]

theorem signed_eq (cs : List G) :
    expand {0} cs - expand {0} cs = signed {0} cs := by
  rw [diff_expand]
  simp

theorem bounds [Fintype G] [Nontrivial G] {cs : List G} (hi : Independent a b)
    (hn : ∀ c ∈ cs, c ≠ 0) (ha : Aperiodic (signed {0} (a :: b :: cs))) :
    let P := expand {0} (a :: b :: cs)
    2 * (a :: b :: cs).length ≤ P.card ∧ 2 * P.card ≤ Fintype.card G := by
  rw [← signed_eq] at ha
  change Aperiodic (expand (square a b) cs - expand (square a b) cs) at ha
  refine ⟨?_, upper_aperiodic ha⟩
  have h := iterate_growth (square_wide hi) hn ha
  rw [four hi] at h
  change 2 * (a :: b :: cs).length ≤ (expand (square a b) cs).card
  rw [List.length_cons, List.length_cons]
  omega

/-- Symmetric expansion adds two points if the expanded set is not c-periodic. -/
theorem signed_step (S : Finset G) (c : G) (hn : ¬Period (S + {0,c,-c}) c) :
    S.card + 2 ≤ (S + {0,c,-c}).card := by
  let D := S + {0,c,-c}
  have inc : S ⊆ D := fun w hw => mem_add.mpr ⟨w,hw,0,by simp,add_zero w⟩
  have plus : ∀ w ∈ S, w + c ∈ D := fun w hw => mem_add.mpr ⟨w,hw,c,by simp,rfl⟩
  have minus : ∀ w ∈ S, w - c ∈ D :=
    fun w hw => mem_add.mpr ⟨w,hw,-c,by simp, (sub_eq_add_neg _ _).symm⟩
  have ex : ∃ x ∈ D, x + c ∉ D := by
    by_contra h
    exact hn (fun x hx => by_contra fun hh => h ⟨x,hx,hh⟩)
  obtain ⟨x,hx,hxc⟩ := ex
  have out : x ∉ S := fun h => hxc (plus x h)
  have ex' : ∃ y ∈ S, y - c ∉ S := by
    by_contra h
    have hm : Period S (-c) := by
      intro y hy
      rw [← sub_eq_add_neg]
      by_contra hh
      exact h ⟨y, hy, hh⟩
    have hp : Period S c := fun y hy => by simpa using backward hm hy
    obtain ⟨w,hw,t,ht,he⟩ := mem_add.mp hx
    apply out
    rw [← he]
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · simpa
    · exact hp _ hw
    · exact hm _ hw
  obtain ⟨y,hy,hyc⟩ := ex'
  have hne : x ≠ y - c := by
    intro he
    apply hxc
    rw [he, sub_add_cancel]
    exact inc hy
  have sub : ({x, y-c} : Finset G) ⊆ D \ S := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_sdiff.mpr ⟨hx,out⟩
    · exact mem_sdiff.mpr ⟨minus y hy,hyc⟩
  have h := card_le_card sub
  rw [card_pair hne] at h
  have := card_sdiff_add_card_eq_card inc
  change S.card + 2 ≤ D.card
  omega

theorem signed_lower {cs : List G} (hn : ∀ c ∈ cs, c ≠ 0)
    (ha : Aperiodic (expand P cs - expand P cs)) :
    (P-P).card + 2 * cs.length ≤ (expand P cs - expand P cs).card := by
  induction cs generalizing P with
  | nil => simp [expand]
  | cons c cs ih =>
    have hap := prior (P := extend P c) (cs := cs) ha
    rw [diff_extend] at hap
    have h := signed_step (P-P) c (fun h => hn c (by simp) (hap c h))
    have htail := ih (P := extend P c) (fun t ht => hn t (List.mem_cons_of_mem _ ht)) ha
    rw [diff_extend] at htail
    rw [List.length_cons, expand]
    omega

theorem signed_card {cs : List G} (hn : ∀ c ∈ cs, c ≠ 0)
    (ha : Aperiodic (signed {0} cs)) :
    2 * cs.length + 1 ≤ (signed {0} cs).card := by
  rw [← signed_eq] at ha
  have h := signed_lower hn ha
  rw [signed_eq] at h
  simpa [Nat.add_comm] using h

end ErdosStraus.SignedGrowth
