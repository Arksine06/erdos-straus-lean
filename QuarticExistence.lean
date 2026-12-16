import QuarticCore
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A short congruence vector by a finite second moment argument

Color a four-dimensional integer box by residues in each coordinate
and by one further linear congruence on the quotients. A lower bound
on distances within each color bounds its total signed weight.
The sum of the weights over the entire box gives the contradiction.
-/

namespace ErdosStraus.QuarticCore

open Finset

private theorem pairSum {α : Type*} (s : Finset α) (x : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) ≤
      2 * (s.card : ℤ) * ∑ i ∈ s, x i^2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  rw [← mul_sum]
  nlinarith [sq_nonneg (∑ i ∈ s, x i)]

/-- The signed weights of a separated set sum to at most the weight at zero. -/
private theorem separated {α : Type*} [DecidableEq α] (s : Finset α)
    (a b c d : α → ℤ) {W : ℤ} (hw : 0 ≤ W)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      4*W ≤ H (a i-a j) (b i-b j) (c i-c j) (d i-d j)) :
    (∑ i ∈ s, (6*W - 3*H (a i) (b i) (c i) (d i))) ≤ 6*W := by
  by_cases h : s.Nonempty
  · have pos : 0 < (s.card : ℤ) := by exact_mod_cast card_pos.mpr h
    have low : (s.card : ℤ) * ((s.card : ℤ) * (4*W) - 4*W) ≤
        ∑ i ∈ s, ∑ j ∈ s, H (a i-a j) (b i-b j) (c i-c j) (d i-d j) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i hi
      rw [← nsmul_eq_mul, ← sum_const,
        show 4*W = (∑ j ∈ s, if i=j then 4*W else 0) from
          (by rw [sum_ite_eq, if_pos hi])]
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro j hj
      by_cases e : i=j
      · subst j
        simp [H, hi]
      · simp only [e, if_false, sub_zero, sum_ite_eq, if_pos hi]
        exact sep i hi j hj e
    have high : (∑ i ∈ s, ∑ j ∈ s, H (a i-a j) (b i-b j) (c i-c j) (d i-d j)) ≤
        2 * (s.card : ℤ) * (∑ i ∈ s, H (a i) (b i) (c i) (d i)) := by
      simp only [H, sum_add_distrib, ← mul_sum]
      linarith only [pairSum s a, pairSum s b, pairSum s c, pairSum s d]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [low.trans high]
  · simp [not_nonempty_iff_eq_empty.mp h,hw]

private abbrev Box (n : ℕ) := Fin n × Fin n × Fin n × Fin n

private def coord {n : ℕ} (i : Fin n) : ℤ := 2*(i.val : ℤ)+1-n

private theorem coordMoment (n : ℕ) :
    3 * (∑ i : Fin n, coord i ^ 2) = (n : ℤ) * ((n : ℤ)^2 - 1) := by
  let F (i : ℕ) := (2*(i : ℤ) - n)^3
  have p : ∀ i : ℕ, F (i+1) - F i = 6*(2*(i : ℤ)+1-n)^2 + 2 := by
    intro i
    unfold F
    push_cast
    ring
  have h := sum_range_sub F n
  simp_rw [p] at h
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
  unfold F at h
  push_cast at h
  unfold coord
  rw [Fin.sum_univ_eq_sum_range (fun i => (2*(i : ℤ)+1-n)^2) n]
  linarith only [h]


private def weight {n : ℕ} (W : ℤ) (x : Box n) : ℤ :=
  6*W - 3*H (coord x.1) (coord x.2.1) (coord x.2.2.1) (coord x.2.2.2)

private theorem boxWeight (n : ℕ) (W : ℤ) :
    (∑ x : Box n, weight W x) =
      (n : ℤ)^4 * (6*W-7*((n : ℤ)^2-1)) := by
  simp only [weight, H, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib,
    sum_const, card_univ, Box, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    nsmul_eq_mul, ← mul_sum]
  linear_combination -7 * (n : ℤ)^3 * coordMoment n

private abbrev Color (M B : ℕ) := Fin M × Fin M × Fin M × Fin M × ZMod B

private def remCoord {n M : ℕ} (hm : 0 < M) (i : Fin n) : Fin M :=
  ⟨i.val % M, Nat.mod_lt _ hm⟩

private def quotCoord {n : ℕ} (M : ℕ) (i : Fin n) : ℤ := (i.val / M : ℕ)

private def color {n B M : ℕ} (hm : 0 < M) (t : ZMod B) (x : Box n) : Color M B :=
  (remCoord hm x.1, remCoord hm x.2.1, remCoord hm x.2.2.1, remCoord hm x.2.2.2,
   g (R := ZMod B) (quotCoord M x.1 : ℤ) (quotCoord M x.2.1 : ℤ)
     (quotCoord M x.2.2.1 : ℤ) (quotCoord M x.2.2.2 : ℤ) t)

private theorem diffCoord {n M : ℕ} {hm : 0 < M} {i j : Fin n}
    (eq : remCoord hm i = remCoord hm j) :
    coord i - coord j = 2*(M : ℤ)*(quotCoord M i - quotCoord M j) := by
  have r : i.val%M = j.val%M := congrArg Fin.val eq
  have hi : (i.val%M : ℕ) + (M : ℤ)*quotCoord M i = i.val := by
    unfold quotCoord
    exact_mod_cast Nat.mod_add_div i.val M
  have hj : (j.val%M : ℕ) + (M : ℤ)*quotCoord M j = j.val := by
    unfold quotCoord
    exact_mod_cast Nat.mod_add_div j.val M
  rw [r] at hi
  unfold coord
  linarith only [hi,hj]

private theorem sameCoord {n M : ℕ} {hm : 0 < M} {i j : Fin n}
    (eq : remCoord hm i = remCoord hm j) (zero : quotCoord M i - quotCoord M j = 0) :
    i = j := by
  have h := diffCoord eq
  rw [zero, mul_zero] at h
  unfold coord at h
  exact Fin.ext (by omega)


/-- Lower bound on the height of each nonzero congruence vector. -/
private def Lower {B : ℕ} (t : ZMod B) (S : ℕ) : Prop :=
  ∀ a b c d : ℤ, g (a : ZMod B) (b : ZMod B) (c : ZMod B) (d : ZMod B) t = 0 →
    ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) → (S : ℤ) ≤ H a b c d

private theorem colorSeparation {n M S B : ℕ} {hm : 0 < M} {t : ZMod B}
    (lower : Lower t S) {x y : Box n} (ne : x ≠ y) (eq : color hm t x = color hm t y) :
    4*((M : ℤ)^2*S) ≤
      H (coord x.1 - coord y.1) (coord x.2.1 - coord y.2.1)
        (coord x.2.2.1 - coord y.2.2.1) (coord x.2.2.2 - coord y.2.2.2) := by
  simp only [color, Prod.mk.injEq] at eq
  obtain ⟨ha,hb,hc,hd,hg⟩ := eq
  have h := lower (quotCoord M x.1 - quotCoord M y.1)
    (quotCoord M x.2.1 - quotCoord M y.2.1)
    (quotCoord M x.2.2.1 - quotCoord M y.2.2.1)
    (quotCoord M x.2.2.2 - quotCoord M y.2.2.2)
  have low := h (by
      push_cast
      unfold g at *
      linear_combination hg) (by
      rintro ⟨za,zb,zc,zd⟩
      exact ne (Prod.ext (sameCoord ha za) (Prod.ext (sameCoord hb zb)
        (Prod.ext (sameCoord hc zc) (sameCoord hd zd)))))
  rw [diffCoord ha,diffCoord hb,diffCoord hc,diffCoord hd]
  have p := mul_le_mul_of_nonneg_left low (show 0 ≤ 4*(M : ℤ)^2 by positivity)
  unfold H at p ⊢
  linarith only [p]

/-- The four residues and one congruence give at most M^4 B colors. -/
private theorem boxBound {M S B : ℕ} [NeZero B] {t : ZMod B} (hm : 0 < M)
    (lower : Lower t S) (n : ℕ) :
    (n : ℤ)^4 * (6*((M : ℤ)^2*S)-7*((n : ℤ)^2-1)) ≤
      (M : ℤ)^4 * B * (6*((M : ℤ)^2*S)) := by
  classical
  let W := (M : ℤ)^2*S
  have card : (Fintype.card (Color M B) : ℤ) = (M : ℤ)^4*B := by
    simp only [Color, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul]
    ring
  rw [← boxWeight, ← card, ← nsmul_eq_mul, ← card_univ, ← sum_const,
    ← sum_fiberwise univ (color hm t) (weight W)]
  apply sum_le_sum
  intro j _
  apply separated _ (fun x : Box n => coord x.1) (fun x => coord x.2.1)
    (fun x => coord x.2.2.1) (fun x => coord x.2.2.2) (W := W) (by unfold W; positivity)
  intro x hx y hy xy
  exact colorSeparation lower xy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)


/-- A fixed scale of 100 makes the integer rounding uniform even at S = 1. -/
private theorem chosenWidth {S : ℕ} (hs : 0 < S) :
    ∃ n : ℕ, 5400*(S : ℤ) ≤ (n : ℤ)^2 ∧ (n : ℤ)^2 ≤ 5600*(S : ℤ) := by
  let n := Nat.sqrt (5600*S)
  have up : n^2 ≤ 5600*S := by simpa [pow_two] using Nat.sqrt_le (5600*S)
  have more : 5600*S < (n+1)^2 := Nat.lt_succ_sqrt' (5600*S)
  have lin : n ≤ 75*S := by
    nlinarith [Nat.mul_le_mul_left S (show 1 ≤ S by omega)]
  have lo : 5400*S ≤ n^2 := by nlinarith
  exact ⟨n,by exact_mod_cast lo,by exact_mod_cast up⟩

private theorem heightBound {S B : ℕ} [NeZero B] {t : ZMod B}
    (hs : 0 < S) (lower : Lower t S) : S^2 ≤ 10*B := by
  obtain ⟨n,lo,up⟩ := chosenWidth hs
  have bound := boxBound (by decide : 0 < 100) lower n
  have p : 0 < (S : ℤ) := by exact_mod_cast hs
  have h₁ : (5400*(S : ℤ))^2 ≤ (n : ℤ)^4 := by
    rw [show (n : ℤ)^4 = ((n : ℤ)^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) lo 2
  have h₂ : 20800*(S : ℤ) ≤ 6*((100 : ℤ)^2*S)-7*((n : ℤ)^2-1) := by
    linarith only [up]
  have key := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num at bound
  have final : (S : ℤ)^2 ≤ 10*B := by
    apply (mul_le_mul_iff_right₀ p).mp
    linarith only [key.trans bound, show 0 ≤ (S : ℤ)^3 by positivity]
  exact_mod_cast final

/-- A short nonzero vector exists for any modular evaluation point.
No polynomial equation at that point is required for the box argument. -/
theorem shortVector {B : ℕ} (pos : 0 < B) (t : ZMod B) :
    ∃ a b c d : ℤ, g (a : ZMod B) (b : ZMod B) (c : ZMod B) (d : ZMod B) t = 0 ∧
      ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧ H a b c d ^ 2 ≤ 10*(B : ℤ) := by
  let _ : NeZero B := ⟨pos.ne'⟩
  by_contra bad
  let S := Nat.sqrt (10*B) + 1
  have lower : Lower t S := by
    intro a b c d hg nz
    by_contra! h
    have hi : H a b c d ≤ (Nat.sqrt (10*B) : ℤ) := by
      unfold S at h
      omega
    have low : 0 ≤ H a b c d := by unfold H; positivity
    have hh := pow_le_pow_left₀ low hi 2
    have upper : (Nat.sqrt (10*B) : ℤ)^2 ≤ 10*(B : ℤ) := by
      rw [pow_two]
      exact_mod_cast Nat.sqrt_le (10*B)
    exact bad ⟨a,b,c,d,hg,nz,hh.trans upper⟩
  exact (Nat.lt_succ_sqrt' (10*B)).not_ge (heightBound (Nat.succ_pos _) lower)

/-- The short vector and quartic descent give exact norm B at the chosen
modular root, with both quadratic coordinates primitive and invertible. -/
theorem exactOfRoot {B : ℕ} {t : ZMod B} (pos : 0 < B)
    (res : B%16 = 1 ∨ B%16 = 15) (root : f t = 0) :
    ∃ i j k l : ℤ, g (i : ZMod B) (j : ZMod B) (k : ZMod B) (l : ZMod B) t = 0 ∧
      N i j k l = (B : ℤ) ∧ Int.gcd (X i j k l) (Y i j k l) = 1 ∧
      Int.gcd (X i j k l) (B : ℤ) = 1 ∧ Int.gcd (Y i j k l) (B : ℤ) = 1 := by
  obtain ⟨a,b,c,d,hg,nz,small⟩ := shortVector pos t
  exact exactOfEllipsoid pos res root hg nz small

end ErdosStraus.QuarticCore
