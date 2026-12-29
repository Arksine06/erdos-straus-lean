import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Exponent correction for a fixed residual exponent. The group decomposition
and the selection of prime factors are separate steps.
-/

namespace ErdosStraus.ExponentLift

/-- Exponent correction by a short interval and one position of exponent 2k. -/
def Reach (k v t : ℤ) : Prop :=
  ∃ a b : ℤ, -v ≤ a ∧ a ≤ v ∧ (b = 0 ∨ b = 1) ∧ 4*k ∣ a + 2*k*b + t

/-- The exponent obstruction modulo 12 for the row modulo 35.
The coefficient b can account for both occurrences of the residue 29. -/
theorem gap35 {a b c e : ℤ} (lo : -2 ≤ a) (hi : a ≤ 2)
    (odd : (c+e) % 2 = 1) : (a + 6*b + 9*c + 3*e) % 12 ≠ 0 := by
  omega

theorem half_gap {k a b t : ℤ} (hk : 0 < k) (lo : -k < a) (hi : a < k)
    (ht : t % (2*k) = k) : ¬ 4*k ∣ a + 2*k*b + t := by
  rintro ⟨m, hm⟩
  have h := Int.emod_add_mul_ediv t (2*k)
  rw [ht] at h
  let q := 2*m - b - t / (2*k)
  have eq : a + k = 2*k*q := by
    dsimp [q]
    linear_combination hm + h
  rcases le_or_gt q 0 with hq | hq
  · have := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*k by omega)
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ 2*k by omega)
    omega

theorem correct {k v t a q : ℤ} (lo : -v ≤ a) (hi : a ≤ v)
    (ht : a + t = 2*k*q) : Reach k v t := by
  let m := (q+1) / 2
  let b := 2*m-q
  have hb : b = 0 ∨ b = 1 := by
    dsimp [b,m]
    omega
  refine ⟨a,b,lo,hi,hb,m,?_⟩
  dsimp [b]
  linear_combination ht

theorem centered {k t : ℤ} (hk : 0 < k) :
    ∃ a q : ℤ, -k < a ∧ a ≤ k ∧ a + t = 2*k*q ∧ (a = k → t % (2*k) = k) := by
  let r := t % (2*k)
  let q := t / (2*k)
  have h : r + 2*k*q = t := Int.emod_add_mul_ediv t (2*k)
  have h₀ : 0 ≤ r := Int.emod_nonneg t (by omega)
  have h₁ : r < 2*k := Int.emod_lt_of_pos t (by omega)
  by_cases hr : r < k
  · exact ⟨-r,q,by omega,by omega,by omega,by omega⟩
  · refine ⟨2*k-r,q+1,by omega,by omega,?_,?_⟩
    · rw [mul_add, mul_one]
      omega
    · change 2*k-r = k → r = k
      omega

theorem full {k v t : ℤ} (hk : 0 < k) (hv : k ≤ v) : Reach k v t := by
  obtain ⟨a,q,lo,hi,h,_⟩ := centered (t := t) hk
  exact correct (by omega) (by omega) h

theorem boundary {k t : ℤ} (hk : 0 < k) :
    Reach k (k-1) t ↔ t % (2*k) ≠ k := by
  constructor
  · rintro ⟨a,b,lo,hi,_,h⟩ ht
    exact half_gap hk (by omega) (by omega) ht h
  · intro ht
    obtain ⟨a,q,lo,hi,h,he⟩ := centered (t := t) hk
    have : a ≠ k := fun e => ht (he e)
    exact correct (by omega) (by omega) h

end ErdosStraus.ExponentLift
