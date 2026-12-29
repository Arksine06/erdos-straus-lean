import GapIdentity
import GapRatio
import GapBound
import MixedIndices

/-!
# Separation of mixed pairs

The inputs are two strict solutions of the rational equation and their
divisibility types. The reduced fraction and its signed step are internal.
-/

namespace ErdosStraus.MixedGap

open PairSpacing MixedIndices

variable {p H x y₁ z₁ y₂ z₂ : ℕ}

/-- The small-row hypothesis also puts this row below p. -/
theorem window (hp : p.Prime) (h24 : p % 24 = 1) (hs : H^2 ≤ 2*p) :
    6*(H : ℤ) < p :=
  GapBound.window (by exact_mod_cast minimum hp h24) (by exact_mod_cast hs)

/-- The equality branch comes with the correct orientation of the two triples. -/
theorem dichotomy (hp : p.Prime) (h24 : p % 24 = 1) (he : H+p = 4*x)
    (hh : 0 < H) (hs : H^2 ≤ 2*p)
    (A : Sol p x y₁ z₁) (B : Sol p x y₂ z₂)
    (hi : First p x y₁ z₁) (hii : Second p x y₂ z₂) :
    (gap p x y₁ z₁ y₂ z₂ = 1 ∧ y₂ < y₁ ∧ z₁ < z₂) ∨
    16 < gap p x y₁ z₁ y₂ z₂ := by
  have wh := window hp h24 hs
  have hlt : H < p := by omega
  obtain ⟨a,v,_,da,ca,hy₁,hz₁,hv⟩ := first hp he hh hlt A hi
  obtain ⟨b,w,hb,_,cb,hy₂,hz₂,hw⟩ := second hp he hh hlt B hii
  obtain ⟨m,n,hm,hn,hc,hr,j,step⟩ := GapRatio.reduce hp h24 he hh hlt hb da ca cb
  have pq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have xq : (0 : ℚ) < x := by exact_mod_cast (show 0 < x from A.1)
  have bq : (0 : ℚ) < b := by exact_mod_cast hb
  have mq : (0 : ℚ) < m := by exact_mod_cast hm
  have nq : (0 : ℚ) < n := by exact_mod_cast hn
  obtain ⟨dy,dz⟩ := differences (p := p) (H := H) (a := a) (v := v) (w := w)
    (y₁ := y₁) (z₁ := z₁) (y₂ := y₂) (z₂ := z₂) (m := m) (n := n) (j := j)
    xq (by exact_mod_cast hh) bq (by exact_mod_cast he)
    (by exact_mod_cast hy₁) (by exact_mod_cast hz₁) (by exact_mod_cast hv)
    (by exact_mod_cast hy₂) (by exact_mod_cast hz₂) (by exact_mod_cast hw)
    (by exact_mod_cast hr) (by exact_mod_cast step)
  have eq : gap p x y₁ z₁ y₂ z₂ * ((m : ℚ)*n) = ((m : ℚ)-p*j)^2 :=
    normalized pq xq bq mq nq dy dz
  by_cases hj : j = 0
  · subst j
    simp only [zero_mul, add_zero] at step
    have nm : n = m := by omega
    simp only [Int.cast_zero, mul_zero, sub_zero] at eq dy dz
    left
    refine ⟨?_, ?_, ?_⟩
    · apply mul_right_cancel₀ (mul_pos mq nq).ne'
      rw [eq, nm, one_mul, sq]
    · have h : (0 : ℚ) < (y₁ : ℚ) - y₂ :=
        pos_of_mul_pos_right (dy.symm ▸ mul_pos bq mq) nq.le
      exact_mod_cast sub_pos.mp h
    · have h : (0 : ℚ) < (z₂ : ℚ) - z₁ :=
        pos_of_mul_pos_right (dz.symm ▸ mul_pos (mul_pos pq xq) mq) (by positivity)
      exact_mod_cast sub_pos.mp h
  · right
    have h := GapBound.bound (by exact_mod_cast hh) wh (by exact_mod_cast hm)
      (by exact_mod_cast hc) step hj
    apply (mul_lt_mul_iff_of_pos_right (mul_pos mq nq)).mp
    rw [eq, ← mul_assoc]
    exact_mod_cast h

/-- Theorem 2. The excluded interval is (1,16], including its right endpoint. -/
theorem separation (hp : p.Prime) (h24 : p % 24 = 1) (he : H+p = 4*x)
    (hh : 0 < H) (hs : H^2 ≤ 2*p)
    (A : Sol p x y₁ z₁) (B : Sol p x y₂ z₂)
    (hi : First p x y₁ z₁) (hii : Second p x y₂ z₂) :
    gap p x y₁ z₁ y₂ z₂ = 1 ∨ 16 < gap p x y₁ z₁ y₂ z₂ :=
  (dichotomy hp h24 he hh hs A B hi hii).imp_left And.left

end ErdosStraus.MixedGap
