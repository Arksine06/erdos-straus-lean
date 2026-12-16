import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-! # Spacing between lifts of distinct multipliers

The same modulus and the same remainder parameter s are used for both
hits. The elimination only needs the least common multiple of the two
scales. This retains their gcd in the product bound.
-/

namespace ErdosStraus.LiftSpacing

variable {q s A B r v R u w a b t z : ℕ}

private theorem eliminate (hs : 0 < s) (ha : 0 < A) (hab : A ≤ B)
    (left : q ∣ R*(A*s-1)) (right : q ∣ R*(B*s-1)) :
    q ∣ R*(B-A) := by
  have pa : A*s-1+1 = A*s := Nat.sub_add_cancel (Nat.mul_pos ha hs)
  have pb : B*s-1+1 = B*s := Nat.sub_add_cancel (Nat.mul_pos (ha.trans_le hab) hs)
  have eq : B*(R*(A*s-1))+R*(B-A) = A*(R*(B*s-1)) := by
    apply Nat.add_right_cancel (m := R*A)
    calc
      _ = B*(R*(A*s-1))+R*(B-A+A) := by ring
      _ = B*(R*(A*s-1+1)) := by rw [Nat.sub_add_cancel hab]; ring
      _ = A*(R*(B*s-1+1)) := by rw [pa,pb]; ring
      _ = _ := by ring
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right left B)).mpr
  rw [eq]
  exact dvd_mul_of_dvd_right right A

/-- Elimination with a common scale removes s without any coprimality
assumption on the two multipliers or scales. -/
theorem lcmDistance (hs : 0 < s) (ha : 0 < A) (hb : 0 < B)
    (left : q ∣ r*(A*s-1)) (right : q ∣ v*(B*s-1)) :
    q ∣ Nat.lcm r v * Nat.dist A B := by
  have l := left.trans (mul_dvd_mul (Nat.dvd_lcm_left r v) (dvd_refl _))
  have h := right.trans (mul_dvd_mul (Nat.dvd_lcm_right r v) (dvd_refl _))
  rcases le_total A B with ab | ba
  · rw [Nat.dist_eq_sub_of_le ab]
    exact eliminate hs ha ab l h
  · rw [Nat.dist_eq_sub_of_le_right ba]
    exact eliminate hs hb ba h l

theorem productDistance (hs : 0 < s) (ha : 0 < A) (hb : 0 < B)
    (left : q ∣ r*(A*s-1)) (right : q ∣ v*(B*s-1)) :
    q ∣ r*v * Nat.dist A B :=
  (lcmDistance hs ha hb left right).trans (mul_dvd_mul (Nat.lcm_dvd_mul r v) (dvd_refl _))

private theorem distancePos (ne : A ≠ B) : 0 < Nat.dist A B := by
  rcases lt_or_gt_of_ne ne with ab | ba
  · rw [Nat.dist_eq_sub_of_le ab.le]; omega
  · rw [Nat.dist_eq_sub_of_le_right ba.le]; omega

/-- A coefficient-sensitive form of the spacing inequality. -/
theorem bound (ne : A ≠ B) (hr : 0 < r) (hv : 0 < v)
    (hit : q ∣ r*v * Nat.dist A B) :
    min A B * q + (min A B)^2 * (r*v) ≤ (A*r)*(B*v) := by
  have lower := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hr hv) (distancePos ne)) hit
  calc
    _ ≤ min A B * (r*v*Nat.dist A B) + (min A B)^2 * (r*v) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ lower) _
    _ = _ := by
      rcases le_total A B with ab | ba
      · rw [min_eq_left ab,Nat.dist_eq_sub_of_le ab]
        calc
          _ = (A*r)*((B-A+A)*v) := by ring
          _ = _ := by rw [Nat.sub_add_cancel ab]
      · rw [min_eq_right ba,Nat.dist_eq_sub_of_le_right ba]
        calc
          _ = ((A-B+B)*r)*(B*v) := by ring
          _ = _ := by rw [Nat.sub_add_cancel ba]

/-- Distinct multipliers at least two have scaled product strictly above 2q. -/
theorem spacing (ha : 2 ≤ A) (hb : 2 ≤ B) (ne : A ≠ B) (hr : 0 < r) (hv : 0 < v)
    (hit : q ∣ r*v * Nat.dist A B) : 2*q < (A*r)*(B*v) := by
  have h : 2 ≤ min A B := le_min ha hb
  have inc := Nat.mul_le_mul_right q h
  have pos := Nat.mul_pos (Nat.pow_pos (by omega : 0 < min A B) (n := 2)) (Nat.mul_pos hr hv)
  have lower := bound ne hr hv hit
  omega

/-- Keeping the common factor strengthens the leading term. -/
theorem gcdBound (hs : 0 < s) (ha : 0 < A) (hb : 0 < B) (ne : A ≠ B)
    (hr : 0 < r) (hv : 0 < v) (left : q ∣ r*(A*s-1)) (right : q ∣ v*(B*s-1)) :
    min A B * (Nat.gcd r v * q) + (min A B)^2 * (r*v) ≤ (A*r)*(B*v) := by
  apply bound ne hr hv
  have hit := mul_dvd_mul (dvd_refl (Nat.gcd r v)) (lcmDistance hs ha hb left right)
  rw [← Nat.mul_assoc, Nat.gcd_mul_lcm] at hit
  exact hit

/-- Nonnegative offsets retain the spacing, including both step factors. -/
theorem liftSpacing (hs : 0 < s) (ha : 2 ≤ A) (hb : 2 ≤ B) (ne : A ≠ B)
    (hr : 0 < r) (hv : 0 < v) (left : q ∣ r*(A*s-1)) (right : q ∣ v*(B*s-1))
    (hu : 0 < u) (hw : 0 < w) (ht : t = a+A*r*u) (hz : z = b+B*v*w) :
    2*q*(u*w) < t*z := by
  have hit := productDistance hs (by omega : 0 < A) (by omega : 0 < B) left right
  calc
    _ < (A*r)*(B*v)*(u*w) :=
      Nat.mul_lt_mul_of_pos_right (spacing ha hb ne hr hv hit) (Nat.mul_pos hu hw)
    _ = (A*r*u)*(B*v*w) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

variable {D c h : ℕ}

/-- Compare a/B < c/D by the determinant of two fractions in the
same one-sided interval. Only the lower fraction needs the upper
bound on its positive remainder for this asymmetric estimate. -/
theorem intervalProduct (ord : a*D < c*B)
    (left : s*B = q*a+r) (right : s*D = q*c+h)
    (small : 2*r ≤ B) (pos : 0 < h) : 2*q + 2*B ≤ B*D := by
  have det : q*(a*D)+r*D = q*(c*B)+h*B := by
    calc
      _ = (q*a+r)*D := by ring
      _ = (q*c+h)*B := by rw [← left, ← right]; ring
      _ = _ := by ring
  have step := Nat.mul_le_mul_left q (show a*D+1 ≤ c*B from ord)
  rw [Nat.mul_add, Nat.mul_one] at step
  have low := Nat.le_mul_of_pos_left B pos
  have high := Nat.mul_le_mul_right D small
  rw [Nat.mul_assoc] at high
  omega

/-- The integer denominator bound also covers different fractions
written with the same denominator. No reduction assumption is needed. -/
theorem intervalSpacing (hq : 2 ≤ q) (ord : a*D < c*B)
    (left : s*B = q*a+r) (right : s*D = q*c+h)
    (pr : 0 < r) (ph : 0 < h) (small : 2*r ≤ B) (small' : 2*h ≤ D) :
    2*q ≤ (max B D - 1)*(max B D - 2) := by
  have aux := intervalProduct ord left right small ph
  rcases lt_trichotomy B D with lt | eq | gt
  · rw [max_eq_right lt.le]
    have lower : 2*q ≤ B*(D-2) := by rw [Nat.mul_sub, Nat.mul_comm B 2]; omega
    exact lower.trans (Nat.mul_le_mul_right _ (by omega : B ≤ D-1))
  · subst D
    rw [max_self]
    have ac : a < c := Nat.lt_of_mul_lt_mul_right ord
    have step := Nat.mul_le_mul_left q (show a+1 ≤ c from ac)
    rw [Nat.mul_add, Nat.mul_one] at step
    have lower : 2*q ≤ B-2 := by omega
    exact lower.trans (Nat.le_mul_of_pos_left _ (by omega))
  · rw [max_eq_left gt.le]
    have prod := Nat.mul_le_mul_left B (show D+1 ≤ B from gt)
    rw [Nat.mul_add, Nat.mul_one] at prod
    have eq : (B-1)*(B-2)+3*B = B*B+2 := by
      have lo : B-2+2 = B := by omega
      calc
        _ = (B-2+1)*(B-2)+3*(B-2+2) := by rw [lo,show B-2+1 = B-1 by omega]
        _ = (B-2+2)*(B-2+2)+2 := by ring
        _ = _ := by rw [lo]
    omega

end ErdosStraus.LiftSpacing
