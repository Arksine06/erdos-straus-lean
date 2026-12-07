import UniversalGlue

/-!
# Strictly ordered solutions for the even and three-mod-four cases

The two constructions split 1/u into 1/(u+1) and 1/(u(u+1)).
All divisibility and strict inequalities are explicit in the natural-number
statements below.
-/

namespace ErdosStraus.Easy
open ErdosStraus.Universal

/-- For n = 2k with k at least two, split one copy of 1/k. -/
theorem evenFormula {k : Nat} (hk : 2 ≤ k) :
    k < k+1 ∧ k+1 < k*(k+1) ∧ Decomposition (2*k) k (k+1) (k*(k+1)) := by
  have hlt : 1*(k+1) < k*(k+1) := (Nat.mul_lt_mul_right (by omega : 0 < k+1)).mpr (by omega)
  refine ⟨by omega, by simpa using hlt, by omega, by omega, Nat.mul_pos (by omega) (by omega), ?_⟩
  grind

theorem evenInput {n : Nat} (hn : 2 < n) (even : n % 2 = 0) :
    ∃ x y z, x < y ∧ y < z ∧ Decomposition n x y z := by
  have hk : 2 ≤ n/2 := by omega
  obtain ⟨hxy,hyz,h⟩ := evenFormula hk
  have he : 2*(n/2)=n := by omega
  rw [he] at h
  exact ⟨_,_,_,hxy,hyz,h⟩

/-- For n+1 = 4t, first write 4/n as 1/t + 1/(nt). -/
theorem threeModFourFormula {n t : Nat} (hn : 2 < n) (step : n+1=4*t) :
    t < n*t+1 ∧ n*t+1 < (n*t)*(n*t+1) ∧
    Decomposition n t (n*t+1) ((n*t)*(n*t+1)) := by
  have ht : 0 < t := by omega
  have hlt : 1*t < n*t := (Nat.mul_lt_mul_right ht).mpr (by omega)
  have hut : t < n*t := by simpa using hlt
  have hlt' : 1*(n*t+1) < (n*t)*(n*t+1) :=
    (Nat.mul_lt_mul_right (by omega : 0 < n*t+1)).mpr (by omega)
  refine ⟨by omega, by simpa using hlt', ht, by omega, Nat.mul_pos (by omega) (by omega), ?_⟩
  grind

theorem threeModFourInput {n : Nat} (residue : n % 4 = 3) :
    ∃ x y z, x < y ∧ y < z ∧ Decomposition n x y z := by
  have step : n+1=4*((n+1)/4) := by omega
  exact ⟨_,_,_,threeModFourFormula (by omega) step⟩

end ErdosStraus.Easy
