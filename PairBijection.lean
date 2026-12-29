import ExactSpacing

/-!
# The parameter and its ordered pair

A pair is recorded as (y,z,t,D) for the two strict solutions
(x,y+t,z) and (x,y,z+D).  Both maps of the equivalence use natural
number arithmetic.  The spacing fixes y and z as well as the differences.
-/

namespace ErdosStraus.PairBijection

open PairSpacing

variable {p x H y z t D : ℕ}

/-- The common divisor parameters available in a row. -/
abbrev Witness (x H : ℕ) := {w : ℕ // 0 < w ∧ 4*w ∣ x ∧ H ∣ 4*w+1}

/-- Strict pairs with the prescribed product of the positive differences. -/
abbrev Pairs (p x : ℕ) := {u : ℕ × ℕ × ℕ × ℕ //
  0 < u.2.2.1 ∧ 0 < u.2.2.2 ∧
  Sol p x (u.1 + u.2.2.1) u.2.1 ∧ Sol p x u.1 (u.2.1 + u.2.2.2) ∧
  4*u.2.2.1*u.2.2.2 = p*x}

/-- The two smaller coordinates are forced by the two differences. -/
theorem centers (hp : 0 < p) (he : H+p = 4*x) (hh : 0 < H)
    (ht : 0 < t) (hd : 0 < D)
    (A : Sol p x (y+t) z) (B : Sol p x y (z+D)) (gap : 4*t*D = p*x) :
    H*y = p*x+p*t ∧ H*z = p*x+p*D := by
  obtain ⟨r,b,hr,hb,rb,_⟩ := ReverseSpacing.split he hp hh A
  obtain ⟨a,s,ha,hs,asq,_⟩ := ReverseSpacing.split he hp hh B
  rw [Nat.mul_add] at hr hs
  have er : r = a+H*t := by omega
  have es : s = b+H*D := by omega
  have ad : a*D = b*t := by
    apply Nat.eq_of_mul_eq_mul_left hh
    apply Nat.add_left_cancel (n := a*b)
    calc
      _ = a*s := by rw [es]; ring
      _ = r*b := asq.trans rb.symm
      _ = _ := by rw [er]; ring
  have prod : (p*t+H*t)*(p*D) = r*b := by
    calc
      _ = (H+p)*t*(p*D) := by ring
      _ = p*x*(4*t*D) := by rw [he]; ring
      _ = r*b := by rw [gap,rb,pow_two]
  have ea : a = p*t := by
    rcases lt_trichotomy a (p*t) with h|h|h
    · have bl : b < p*D := by
        apply Nat.lt_of_mul_lt_mul_right (a := t)
        rw [← ad,show p*D*t = p*t*D by ring]
        exact Nat.mul_lt_mul_of_pos_right h hd
      have rl : r < p*t+H*t := by omega
      have e := lt_of_le_of_lt (Nat.mul_le_mul_right b rl.le)
        (Nat.mul_lt_mul_of_pos_left bl (by positivity : 0 < p*t+H*t))
      exact (e.ne prod.symm).elim
    · exact h
    · have bl : p*D < b := by
        apply Nat.lt_of_mul_lt_mul_right (a := t)
        rw [← ad,show p*D*t = p*t*D by ring]
        exact Nat.mul_lt_mul_of_pos_right h hd
      have rl : p*t+H*t < r := by omega
      have e := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left bl (by positivity : 0 < p*t+H*t))
        (Nat.mul_le_mul_right b rl.le)
      exact (e.ne prod).elim
  have eb : b = p*D := by
    apply Nat.eq_of_mul_eq_mul_right ht
    rw [← ad,ea]
    ring
  exact ⟨by rw [ha,ea],by rw [hb,eb]⟩

/-- The row equation makes the inputs of the divisor recovery coprime. -/
theorem rowCoprime (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H) (hlt : H < p) :
    Nat.Coprime H (p*x) := by
  have hcp := (Nat.coprime_of_lt_prime hh.ne' hlt hp).symm
  apply hcp.mul_right
  have g := Nat.gcd_dvd_left H x
  have d : H.gcd x ∣ H+p := by rw [he]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right H x) _
  have e := (Nat.dvd_add_right g).mp d
  exact Nat.eq_one_of_dvd_one (show H.gcd x ∣ 1 by
    exact hcp.gcd_eq_one ▸ Nat.dvd_gcd g e)

/-- The common first denominator contributes to neither type's divisible denominators. -/
theorem row_not_dvd (he : H+p = 4*x) (hh : 0 < H) (hlt : H < p) : ¬ p ∣ x :=
  Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- Together with `row_not_dvd`, Type I for the first solution and Type II for the second. -/
theorem types (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H) (hlt : H < p)
    (ht : 0 < t) (hd : 0 < D)
    (A : Sol p x (y+t) z) (B : Sol p x y (z+D)) (gap : 4*t*D = p*x) :
    ¬ p ∣ (y+t) ∧ p ∣ z ∧ p ∣ y ∧ p ∣ (z+D) := by
  have hc := rowCoprime hp he hh hlt
  obtain ⟨w,hw,eD,ex,_⟩ := ReverseSpacing.back he hp hh hc ht hd A B gap
  obtain ⟨ey,ez⟩ := centers hp.pos he hh ht hd A B gap
  have nh := Nat.not_dvd_of_pos_of_lt hh hlt
  have dy' : p ∣ H*y := by
    rw [ey]
    exact dvd_add (dvd_mul_right p x) (dvd_mul_right p t)
  have dz' : p ∣ H*z := by
    rw [ez]
    exact dvd_add (dvd_mul_right p x) (dvd_mul_right p D)
  have dy := (hp.dvd_mul.mp dy').resolve_left nh
  have dz := (hp.dvd_mul.mp dz').resolve_left nh
  have tp : t < p := by
    have tx : t ≤ x := by
      rw [ex]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact ⟨fun e => Nat.not_dvd_of_pos_of_lt ht tp ((Nat.dvd_add_right dy).mp e),
    dz,dy,dvd_add dz ⟨w,eD⟩⟩

/-- Given a divisor parameter, compute the two differences and both smaller coordinates. -/
def forward (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H) (hlt : H < p)
    (w : Witness x H) : Pairs p x :=
  let t := x/(4*w.val)
  let D := p*w.val
  ⟨((p*x+p*t)/H, (p*x+p*D)/H, t, D), by
    have hw := w.property.1
    have hx : x = 4*w.val*t := (Nat.mul_div_cancel' w.property.2.1).symm
    have ht : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hx; omega)
    have hd : 0 < D := Nat.mul_pos hp.pos hw
    have hc := rowCoprime hp he hh hlt
    obtain ⟨a,b,A,B,gap⟩ := PairSpacing.paired hw ht hx he hh hlt w.property.2.2 hc
    change 0 < t ∧ 0 < D ∧ Sol p x ((p*x+p*t)/H + t) ((p*x+p*D)/H) ∧
      Sol p x ((p*x+p*t)/H) ((p*x+p*D)/H + D) ∧ 4*t*D = p*x
    obtain ⟨ey,ez⟩ := centers hp.pos he hh ht hd A B gap
    rw [← ey, ← ez, Nat.mul_div_cancel_left _ hh, Nat.mul_div_cancel_left _ hh]
    exact ⟨ht,hd,A,B,gap⟩⟩

/-- Recover the parameter by dividing the larger-denominator difference by p. -/
def inverse (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H) (hlt : H < p)
    (s : Pairs p x) : Witness x H :=
  ⟨s.val.2.2.2 / p, by
    rcases s with ⟨⟨y,z,t,D⟩,ht,hd,A,B,gap⟩
    change 0 < D/p ∧ 4*(D/p) ∣ x ∧ H ∣ 4*(D/p)+1
    obtain ⟨w,hw,eD,ex,hit⟩ := ReverseSpacing.back he hp hh (rowCoprime hp he hh hlt)
      (t := t) (D := D) ht hd A B gap
    rw [eD,Nat.mul_div_cancel_left _ hp.pos]
    exact ⟨hw,⟨t,ex⟩,hit⟩⟩

/-- The bijection between all admissible parameters and all strict pairs in the row. -/
def equivalence (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H) (hlt : H < p) :
    Witness x H ≃ Pairs p x where
  toFun := forward hp he hh hlt
  invFun := inverse hp he hh hlt
  left_inv w := by
    apply Subtype.ext
    change p*w.val/p = w.val
    exact Nat.mul_div_cancel_left _ hp.pos
  right_inv s := by
    rcases s with ⟨⟨y,z,t,D⟩,ht,hd,A,B,gap⟩
    obtain ⟨w,hw,eD,ex,_⟩ := ReverseSpacing.back he hp hh (rowCoprime hp he hh hlt)
      (t := t) (D := D) ht hd A B gap
    obtain ⟨ey,ez⟩ := centers hp.pos he hh (y := y) (z := z) (t := t) (D := D) ht hd A B gap
    have tEq : x/(4*(D/p)) = t := by
      rw [eD,Nat.mul_div_cancel_left _ hp.pos,ex,Nat.mul_div_cancel_left _ (show 0 < 4*w by positivity)]
    have dEq : p*(D/p) = D := by rw [eD,Nat.mul_div_cancel_left _ hp.pos]
    apply Subtype.ext
    change ((p*x+p*(x/(4*(D/p))))/H, (p*x+p*(p*(D/p)))/H, x/(4*(D/p)), p*(D/p)) = (y,z,t,D)
    rw [tEq,dEq,← ey,← ez,Nat.mul_div_cancel_left _ hh,Nat.mul_div_cancel_left _ hh]

/-- The parameter is exactly D/p. The two identities verify that the divisions are exact. -/
theorem recover (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H) (hlt : H < p)
    (s : Pairs p x) :
    ((equivalence hp he hh hlt).symm s).val = s.val.2.2.2 / p ∧
    s.val.2.2.2 = p*((equivalence hp he hh hlt).symm s).val ∧
    x = 4*((equivalence hp he hh hlt).symm s).val*s.val.2.2.1 := by
  refine ⟨rfl,?_⟩
  obtain ⟨w,rfl⟩ := (equivalence hp he hh hlt).surjective s
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,(Nat.mul_div_cancel' w.property.2.1).symm⟩

end ErdosStraus.PairBijection
