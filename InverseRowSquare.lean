import UpstreamTarget
import Mathlib.Tactic.Ring

/-!
# Positive denominators from an inverse row and a square divisibility

The inverse relation s*i = b*h + 1 and the two equations for L and R
force h*R = p*i + 1. The square divisibility supplies the middle
denominator. No assertion is made about finding a suitable row.
-/

namespace ErdosStraus.InverseRowSquare

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p s i b h L R : ℕ}

/-- The complementary product is fixed by the inverse relation. -/
theorem complement (inv : s*i = b*h+1) (left : h*L = p+s)
    (right : R+b = i*L) : h*R = p*i+1 := by
  apply Nat.add_right_cancel (m := b*h)
  calc
    _ = h*(R+b) := by ring
    _ = (h*L)*i := by rw [right]; ring
    _ = _ := by rw [left, Nat.add_mul, inv]; ring

/-- Multiplying R+b = iL by hL gives the required divisibility
without imposing any coprimality condition on b and i. -/
theorem middleDivides (left : h*L = p+s) (right : R+b = i*L)
    (four : 4 ∣ p+s) (square : 4*b ∣ h*L^2) : 4*b ∣ h*L*R := by
  have extra : 4*b ∣ h*L*b := by rw [left]; exact mul_dvd_mul_right four b
  apply (Nat.dvd_add_iff_left extra).mpr
  rw [← Nat.mul_add, right, show h*L*(i*L) = h*L^2*i by ring]
  exact dvd_mul_of_dvd_left square i

private theorem cleared {x y z : ℕ} (hb : 0 < b)
    (inv : s*i = b*h+1) (left : h*L = p+s) (comp : h*R = p*i+1)
    (ex : 4*x = h*L) (ey : 4*b*y = h*L*R) (ez : 4*z = p*(h*R)) :
    4*x*y*z = p*(x*y+x*z+y*z) := by
  have bal : (h*L)*(h*R) = p*(h*R)+h*L+p*b*h := by
    calc
      _ = p*(h*R)+s*(p*i+1) := by rw [left, comp]; ring
      _ = p*(h*R)+(p+s)+p*b*h := by
        rw [show s*(p*i+1) = p*(s*i)+s by ring, inv]
        ring
      _ = _ := by rw [left]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 16*b by omega)
  calc
    _ = (4*x)*(4*b*y)*(4*z) := by ring
    _ = p*(h*L)*R*((h*L)*(h*R)) := by rw [ex, ey, ez]; ring
    _ = p*(h*L)*R*(p*(h*R)+h*L+p*b*h) := by rw [bal]
    _ = p*((4*x)*(4*b*y)+(4*x)*b*(4*z)+(4*b*y)*(4*z)) := by
      rw [ex, ey, ez]
      ring
    _ = _ := by ring

/-- The equations force positive denominators in the prescribed
proportions. Only the positivity of p needs to be assumed. -/
theorem witnesses (hp : 0 < p) (inv : s*i = b*h+1)
    (left : h*L = p+s) (right : R+b = i*L)
    (four : 4 ∣ p+s) (last : 4 ∣ p*i+1) (square : 4*b ∣ h*L^2) :
    ∃ x y z : ℕ, 4*x = p+s ∧ 4*b*y = h*L*R ∧ 4*z = p*(p*i+1) ∧
      Decomposition p x y z := by
  have comp := complement inv left right
  have hL : 0 < h*L := by omega
  have hR : 0 < h*R := by omega
  have mid := Nat.mul_pos hL (Nat.pos_of_mul_pos_left hR)
  have endPos := Nat.mul_pos hp (by omega : 0 < p*i+1)
  obtain ⟨y,ey⟩ := middleDivides left right four square
  obtain ⟨z,ez⟩ := dvd_mul_of_dvd_right last p
  obtain ⟨x,ex⟩ := four
  have hb := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (show 0 < 4*b*y by omega))
  have hy := Nat.pos_of_mul_pos_left (show 0 < 4*b*y by omega)
  exact ⟨x,y,z,ex.symm,ey.symm,ez.symm,by omega,hy,by omega,
    cleared hb inv left comp (ex.symm.trans left.symm) ey.symm (by rw [comp, ez])⟩

/-- The integer quotients are exact and give a positive decomposition. -/
theorem decompose (hp : 0 < p) (inv : s*i = b*h+1)
    (left : h*L = p+s) (right : R+b = i*L)
    (four : 4 ∣ p+s) (last : 4 ∣ p*i+1) (square : 4*b ∣ h*L^2) :
    Decomposition p ((p+s)/4) (h*L*R/(4*b)) (p*(p*i+1)/4) := by
  obtain ⟨x,y,z,ex,ey,ez,w⟩ := witnesses hp inv left right four last square
  have hR : 0 < h*R := by rw [complement inv left right]; omega
  have pos : 0 < 4*b*y := by
    rw [ey]
    exact Nat.mul_pos (by omega) (Nat.pos_of_mul_pos_left hR)
  have hb := Nat.pos_of_mul_pos_right pos
  rw [← ex, ← ey, ← ez, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
    Nat.mul_div_cancel_left _ hb, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  exact w

/-- At a prime congruent to one modulo four these same denominators
can be sorted to meet the strictly ordered rational target. -/
theorem ordered (hp : p.Prime) (r : p % 4 = 1) (inv : s*i = b*h+1)
    (left : h*L = p+s) (right : R+b = i*L)
    (four : 4 ∣ p+s) (last : 4 ∣ p*i+1) (square : 4*b ∣ h*L^2) :
    OrderedTarget p := by
  have w := decompose hp.pos inv left right four last square
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors r hp.eq_one_or_self_of_dvd w)

/-- The row with shift 7775 works throughout this progression.
Writing p+7775 = 972972*v gives L = 4*v. The quotient in the
square divisibility is 429*v². -/
theorem orderedOfShift7775 (hp : p.Prime) (hit : 972972 ∣ p+7775) :
    OrderedTarget p := by
  obtain ⟨v,hv⟩ := hit
  have hvpos : 0 < v := by omega
  refine ordered (s := 7775) (i := 70955) (b := 2268) (h := 243243)
    (L := 4*v) (R := 70955*(4*v)-2268) hp (by omega) (by decide)
    (by omega) (by omega) (by omega) (by omega) ?_
  exact ⟨429*v^2,by ring⟩

/-- Both double-negative progressions supply the factor 4004.
The extra residue modulo 243 supplies the coprime factor. -/
theorem shiftDivides
    (branch : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921)
    (extra : p % 243 = 1) : 972972 ∣ p+7775 := by
  have first : 4004 ∣ p+7775 := by
    have split := Nat.mod_add_div p 3149546400
    rcases branch with h | h
    · exact ⟨52344+786600*(p/3149546400),by omega⟩
    · exact ⟨557424+786600*(p/3149546400),by omega⟩
  have second : 243 ∣ p+7775 := ⟨32+p/243,by omega⟩
  exact (show Nat.Coprime 4004 243 by decide).mul_dvd_of_dvd_of_dvd first second

/-- Strictly ordered rational witnesses for the indicated subprogressions
of both double-negative classes. -/
theorem orderedDoubleNegative (hp : p.Prime)
    (branch : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921)
    (extra : p % 243 = 1) : OrderedTarget p :=
  orderedOfShift7775 hp (shiftDivides branch extra)

end ErdosStraus.InverseRowSquare
