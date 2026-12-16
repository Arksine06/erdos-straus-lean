import Std

/-! # A sharp sublist threshold modulo ten -/

namespace ErdosStraus.WeightTen

/-- A sublist can use each occurrence of a weight at most once. -/
def ReachesSeven (weights : List Nat) : Prop :=
  ∃ s : List Nat, s.Sublist weights ∧
    ∃ e ∈ ([0, 1, 2, 8, 9] : List Nat), (s.sum + e) % 10 = 7

private theorem monotone {s w : List Nat} (sub : s.Sublist w) : s.sum ≤ w.sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [List.sum_cons]; omega
  | cons_cons a _ ih => rw [List.sum_cons, List.sum_cons]; omega

private theorem select {w : List Nat} (bound : ∀ x ∈ w, x ≤ 9) (enough : 5 ≤ w.sum) :
    ∃ s : List Nat, s.Sublist w ∧ 5 ≤ s.sum ∧ s.sum ≤ 9 := by
  induction w with
  | nil => simp at enough
  | cons x w ih =>
    have small := bound x (by simp)
    by_cases large : 5 ≤ x
    · exact ⟨[x], List.Sublist.cons_cons x (List.nil_sublist w),
        by simpa using large, by simpa using small⟩
    by_cases tail : 5 ≤ w.sum
    · obtain ⟨s, sub, low, high⟩ := ih (fun y hy => bound y (by simp [hy])) tail
      exact ⟨s, List.Sublist.cons x sub, low, high⟩
    · exact ⟨x :: w, List.Sublist.refl _, enough, by rw [List.sum_cons]; omega⟩

/-- Without a congruence on the full sum, the exact threshold is five. -/
theorem iffFive {w : List Nat} (bound : ∀ x ∈ w, x ≤ 9) :
    ReachesSeven w ↔ 5 ≤ w.sum := by
  constructor
  · rintro ⟨s, sub, e, allowed, hit⟩
    have le := monotone sub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
    omega
  · intro enough
    obtain ⟨s, sub, low, high⟩ := select bound enough
    refine ⟨s, sub, (17 - s.sum) % 10, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · omega

/-- In the residue class four, the first attainable total is fourteen. -/
theorem iffFourteen {w : List Nat} (bound : ∀ x ∈ w, x ≤ 9) (res : w.sum % 10 = 4) :
    ReachesSeven w ↔ 14 ≤ w.sum := by
  rw [iffFive bound]
  omega

end ErdosStraus.WeightTen
