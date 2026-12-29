import MixedGap
import PairBijection
import ExactSpacing
import Mathlib.Data.Real.Basic

/-!
# Exact pairs and a relaxed search

Every qualifying pair, with Type I listed first, is in the codomain
of the explicit divisor bijection. The row test is independent of the
real tolerance throughout the closed interval from 1 to 16.
-/

namespace ErdosStraus.MixedGap

open PairSpacing MixedIndices

variable {p H x y z t D y₁ z₁ y₂ z₂ : ℕ} {T : ℝ}

/-- In this orientation, the absolute differences are t and D. -/
theorem shifted (hp : 0 < p) (hx : 0 < x) :
    gap p x (y+t) z y (z+D) = 1 ↔ 4*t*D = p*x := by
  have pos : (0 : ℚ) < (p : ℚ)*x := by positivity
  simp only [gap, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℚ) ≤ t),
    abs_of_nonneg (Nat.cast_nonneg D : (0 : ℚ) ≤ D),
    div_eq_iff pos.ne', one_mul]
  norm_cast

/-- Pairwise identification with the exact pairs in Theorem 1. -/
theorem pair_iff (hp : p.Prime) (h24 : p % 24 = 1) (he : H+p = 4*x)
    (hh : 0 < H) (hs : H^2 ≤ 2*p)
    (A : Sol p x y₁ z₁) (B : Sol p x y₂ z₂)
    (hi : First p x y₁ z₁) (hii : Second p x y₂ z₂) (lo : 1 ≤ T) (up : T ≤ 16) :
    (gap p x y₁ z₁ y₂ z₂ : ℝ) ≤ T ↔
    ∃ t D : ℕ, 0 < t ∧ 0 < D ∧ y₁ = y₂+t ∧ z₂ = z₁+D ∧ 4*t*D = p*x := by
  constructor
  · intro small
    have bound : gap p x y₁ z₁ y₂ z₂ ≤ 16 := by exact_mod_cast small.trans up
    obtain ⟨eq,hy,hz⟩ := (dichotomy hp h24 he hh hs A B hi hii).resolve_right
      (not_lt_of_ge bound)
    obtain ⟨t,ey⟩ := Nat.exists_eq_add_of_le hy.le
    obtain ⟨D,ez⟩ := Nat.exists_eq_add_of_le hz.le
    refine ⟨t,D,by omega,by omega,ey,ez,?_⟩
    rw [ey,ez] at eq
    exact (shifted hp.pos A.1).mp eq
  · rintro ⟨t,D,_,_,rfl,rfl,e⟩
    rw [(shifted hp.pos A.1).mpr e, Rat.cast_one]
    exact lo

/-- A row passes the relaxed search precisely when it has a divisor witness. -/
theorem threshold_iff (hp : p.Prime) (h24 : p % 24 = 1) (he : H+p = 4*x)
    (hh : 0 < H) (hs : H^2 ≤ 2*p) (lo : 1 ≤ T) (up : T ≤ 16) :
    (∃ y₁ z₁ y₂ z₂ : ℕ, Sol p x y₁ z₁ ∧ Sol p x y₂ z₂ ∧
      First p x y₁ z₁ ∧ Second p x y₂ z₂ ∧ (gap p x y₁ z₁ y₂ z₂ : ℝ) ≤ T) ↔
    ∃ w : ℕ, 0 < w ∧ 4*w ∣ x ∧ H ∣ 4*w+1 := by
  have wh := window hp h24 hs
  have hlt : H < p := by omega
  rw [ExactSpacing.characterize he hp hh hlt]
  constructor
  · rintro ⟨y₁,z₁,y₂,z₂,A,B,hi,hii,small⟩
    obtain ⟨t,D,ht,hd,rfl,rfl,e⟩ :=
      (pair_iff hp h24 he hh hs A B hi hii lo up).mp small
    exact ⟨y₂,z₁,t,D,ht,hd,A,B,e⟩
  · rintro ⟨y,z,t,D,ht,hd,A,B,e⟩
    have nx := PairBijection.row_not_dvd he hh hlt
    obtain ⟨u,v,a,b⟩ := PairBijection.types hp he hh hlt ht hd A B e
    refine ⟨y+t,z,y,z+D,A,B,⟨nx,Or.inl ⟨u,v⟩⟩,⟨nx,a,b⟩,?_⟩
    rw [(shifted hp.pos A.1).mpr e, Rat.cast_one]
    exact lo

end ErdosStraus.MixedGap
