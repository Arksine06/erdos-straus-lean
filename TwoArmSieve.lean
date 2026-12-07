import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic

/-! # Two-arm Bonferroni bounds

The odd and positive even truncations below bound the indicator that both
arms contain at least one marked factor. The inequalities hold at every input.
-/

namespace ErdosStraus.TwoArm

/-- Truncation of the union count at degree k. -/
def unionSum (k n : ℕ) : ℤ :=
  1 - ∑ j ∈ Finset.range (k+1), ((-1 : ℤ)^j * n.choose j)

def mixed (k u v : ℕ) : ℤ := unionSum k u + unionSum k v - unionSum k (u+v)

def both (u v : ℕ) : ℤ := if 0 < u ∧ 0 < v then 1 else 0

private theorem unionZero (k : ℕ) : unionSum k 0 = 0 := by
  simp [unionSum, Finset.sum_range_succ']

private theorem unionSucc (k n : ℕ) :
    unionSum k (n+1) = 1 - (-1 : ℤ)^k * n.choose k := by
  rw [unionSum, Int.alternating_sum_range_choose_eq_choose]

/-- Endpoint contributions from two disjoint blocks cannot exceed the total. -/
private theorem chooseBlocks (u v k : ℕ) :
    u.choose (k+1) + v.choose (k+1) ≤ (u+v).choose (k+1) := by
  induction v with
  | zero => simp
  | succ b ih =>
    change u.choose (k+1) + (b+1).choose (k+1) ≤ ((u+b)+1).choose (k+1)
    rw [Nat.choose_succ_succ' (u+b) k, Nat.choose_succ_succ' b k]
    have mono := Nat.choose_le_choose k (show b ≤ u+b by omega)
    omega

/-- Exact signed remainder on two nonempty arms. -/
theorem mixedSucc (k u v : ℕ) :
    mixed k (u+1) (v+1) = 1 + (-1 : ℤ)^k *
      (((u+v+1).choose k : ℤ) - u.choose k - v.choose k) := by
  have hsum : u+1+(v+1) = (u+v+1)+1 := by omega
  simp only [mixed, hsum, unionSucc]
  ring

private theorem nonnegativeGap (u v k : ℕ) :
    (0 : ℤ) ≤ ((u+v+1).choose (k+1) : ℤ) - u.choose (k+1) - v.choose (k+1) := by
  have h := chooseBlocks u v k
  have h' := Nat.choose_le_choose (k+1) (show u+v ≤ u+v+1 by omega)
  omega

/-- The lower test has arbitrary positive odd order. -/
theorem oddLower (u v k : ℕ) : mixed (2*k+1) u v ≤ both u v := by
  cases u with
  | zero => simp [mixed, unionZero, both]
  | succ u =>
    cases v with
    | zero => simp [mixed, unionZero, both]
    | succ v =>
      have h := nonnegativeGap u v (2*k)
      rw [mixedSucc, pow_succ, pow_mul]
      simp [both]
      omega

/-- The upper test has arbitrary positive even order. -/
theorem evenUpper (u v k : ℕ) : both u v ≤ mixed (2*(k+1)) u v := by
  cases u with
  | zero => simp [mixed, unionZero, both]
  | succ u =>
    cases v with
    | zero => simp [mixed, unionZero, both]
    | succ v =>
      have h := nonnegativeGap u v (2*k+1)
      have degree : 2*(k+1) = (2*k+1)+1 := by omega
      rw [mixedSucc, pow_mul]
      simp [both, degree]
      omega

/-- A minorant for use with two real-valued Selberg tests. -/
def minorant (x y : ℝ) : ℝ := 2*x*y - (x*y)^2

theorem lossSquare (x y : ℝ) : 1 - minorant x y = (1-x*y)^2 := by
  unfold minorant
  ring

/-- The weight can be any nonnegative true point weight, including a marked weight. -/
theorem weightedMinorant {w : ℝ} (hw : 0 ≤ w) (x y : ℝ) :
    w * minorant x y ≤ w := by
  have h : 0 ≤ 1-minorant x y := (lossSquare x y).symm ▸ sq_nonneg _
  simpa using mul_le_mul_of_nonneg_left (sub_nonneg.mp h) hw

/-- Independently weighted local models may have different marginal losses.
The identity uses the first and second marginal moments, exactly as stated. -/
theorem productModelLoss {α β : Type*} (s : Finset α) (t : Finset β)
    (w x : α → ℝ) (v y : β → ℝ) (L R : ℝ)
    (w0 : ∑ i ∈ s, w i = 1) (v0 : ∑ j ∈ t, v j = 1)
    (w1 : ∑ i ∈ s, w i*x i = 1-L) (v1 : ∑ j ∈ t, v j*y j = 1-R)
    (w2 : ∑ i ∈ s, w i*(x i)^2 = 1-L) (v2 : ∑ j ∈ t, v j*(y j)^2 = 1-R) :
    (∑ i ∈ s, ∑ j ∈ t, w i*v j*(1-minorant (x i) (y j))) = L+R-L*R := by
  have term (i : α) (j : β) :
      w i*v j*(1-minorant (x i) (y j)) =
      w i*v j - (2*(w i*x i))*(v j*y j) + (w i*(x i)^2)*(v j*(y j)^2) := by
    unfold minorant
    ring
  simp_rw [term, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum,
    ← Finset.mul_sum, w0, v0, w1, v1, w2, v2]
  ring

end ErdosStraus.TwoArm
