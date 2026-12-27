import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ErdosStraus.TernaryParity
open Finset
def bit (a : ZMod 3) : ZMod 2 := if a = 0 then 0 else 1

theorem isolate : ∀ a b c : ZMod 3,
    (if (b = 0 ↔ c = 0) then bit a else 0) =
    bit (a+b) + bit (a-b) + (if c = 0 then bit a else 0) := by decide

variable {V ι : Type*} [AddCommGroup V] (f : ι → V →+ ZMod 3)
    (g : V →+ ZMod 3)
def ZeroWeight (s : Finset ι) : Prop := ∀ y, ∑ i ∈ s, bit (f i y) = 0

theorem cut (s : Finset ι) (h : ZeroWeight f s) (u : V) :
    ZeroWeight f (s.filter fun i => f i u = 0 ↔ g u = 0) := by
  intro y
  simp only [sum_filter, isolate, sum_add_distrib, ← map_add, ← map_sub]
  rw [h (y+u), h (y-u)]
  by_cases e : g u = 0 <;> simp [e, h y]

theorem keep [DecidableEq V] (s : Finset ι) (h : ZeroWeight f s) (T : Finset V) :
    ZeroWeight f (s.filter fun i => ∀ u ∈ T, f i u = 0 ↔ g u = 0) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert u T _ ih =>
    have H := cut f g _ ih u
    simpa only [filter_filter, forall_mem_insert, and_comm] using H

theorem kernels (l : V →+ ZMod 3) (u : V) (gu : g u ≠ 0) :
    (∀ y, l y = 0 ↔ g y = 0) ↔ l = g ∨ l = -g := by
  constructor
  · intro h
    have lu := mt (h u).mp gu
    have sign : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a=b ∨ a = -b := by decide
    have fix : ∀ a b c d : ZMod 3, b ≠ 0 → (a=0 ↔ c=0) →
        (a-b=0 ↔ c-d=0) → (a+b=0 ↔ c+d=0) →
        (b=d → a=c) ∧ (b= -d → a= -c) := by decide
    have aux (y : V) := fix (l y) (l u) (g y) (g u) lu (h y)
      (by simpa only [map_sub] using h (y-u)) (by simpa only [map_add] using h (y+u))
    rcases sign _ _ lu gu with e | e
    · exact Or.inl (AddMonoidHom.ext fun y => (aux y).1 e)
    · exact Or.inr (AddMonoidHom.ext fun y => (aux y).2 e)
  · rintro (rfl|rfl) y <;> simp

open Classical in
theorem even_class [Fintype V] (s : Finset ι) (h : ZeroWeight f s) (u : V) (gu : g u ≠ 0) :
    ((s.filter fun i => f i = g ∨ f i = -g).card : ZMod 2) = 0 := by
  have H := keep f g s h univ u
  simp only [mem_univ, forall_const, kernels g _ u gu] at H
  rw [sum_congr (s₂ := s.filter fun i => f i = g ∨ f i = -g) (g := fun _ => (1 : ZMod 2))
    rfl (by
      intro i hi
      rcases (mem_filter.mp hi).2 with e | e <;> simp [e,bit,gu])] at H
  simpa using H

open Classical in
theorem zero_iff [Fintype V] (s : Finset ι) :
    ZeroWeight f s ↔ ∀ (l : V →+ ZMod 3) (u : V), l u ≠ 0 →
    ((s.filter fun i => f i = l ∨ f i = -l).card : ZMod 2) = 0 := by
  constructor
  · exact fun h l u hu => even_class f l s h u hu
  intro h y
  let key (i : ι) : Set V := {v | f i v = 0}
  rw [← sum_fiberwise_of_maps_to (g := key)
      (t := s.image key) (fun i hi => mem_image_of_mem key hi)]
  apply sum_eq_zero
  intro K hK
  obtain ⟨j,_,rfl⟩ := mem_image.mp hK
  by_cases e : f j y = 0
  · apply sum_eq_zero
    intro i hi
    have he : y ∈ key i := (mem_filter.mp hi).2.symm ▸ (show y ∈ key j from e)
    exact if_pos (show f i y = 0 from he)
  · have heq : (s.filter fun i => key i = key j) =
        (s.filter fun i => f i = f j ∨ f i = -f j) := by
      ext i
      simp only [mem_filter, key, Set.ext_iff, Set.mem_ofPred_eq, kernels (f j) _ y e]
    rw [heq]
    calc
      _ = ∑ _i ∈ s.filter (fun i => f i = f j ∨ f i = -f j), (1 : ZMod 2) := by
        apply sum_congr rfl
        intro i hi
        rcases (mem_filter.mp hi).2 with eq | eq <;> simp [bit,eq,e]
      _ = 0 := by simpa using h (f j) y e

end ErdosStraus.TernaryParity
