import EndpointVieta
import UpstreamTarget

/-!
# Weighted double completions

Two forms of the same positive theorem are proved here. A common
rational remainder whose reduced numerator is below m is a unit
fraction. An alternative test uses only the equal partial sums
p/W + 1/t = p/X + 1/u and a gap inequality.
-/

namespace ErdosStraus.WeightedCompletion

open ErdosStraus.Upstream ErdosStraus.Universal

/-- The signed offset divides both inputs. The descent preserves
divisibility when read backwards from the terminal pair (0, |H|).
No coprimality assumption is needed. -/
theorem signedOffset {C H L M : ℤ} (gap : H^2 < C) (lo : 0 ≤ L) (lt : L < M)
    (eq : (M-L+H)^2 = C*L*M) : H ∣ L ∧ H ∣ M := by
  generalize e : M.toNat = n
  induction n using Nat.strong_induction_on generalizing M L H with
  | h n ih =>
    by_cases zero : L = 0
    · subst L
      have hz : M-0+H = 0 := sq_eq_zero_iff.mp (by simpa only [mul_zero,zero_mul] using eq)
      exact ⟨dvd_zero _,⟨-1,by omega⟩⟩
    have pos : 0 < M := by omega
    have ll : 1 ≤ L := by omega
    let P := C*L+2*L-2*H-M
    have prod : M*P = (L-H)^2 := by unfold P; linear_combination -eq
    have nonneg : 0 ≤ P := by
      apply (mul_le_mul_iff_right₀ pos).mp
      rw [mul_zero,prod]
      exact sq_nonneg _
    have diff : (M-L)*(L-P) = C*L^2-H^2 := by unfold P; linear_combination eq
    have cp : 0 < C := lt_of_le_of_lt (sq_nonneg H) gap
    have high : P < L := by
      have big : 1 ≤ L^2 := by nlinarith
      have key : 0 < (M-L)*(L-P) := by
        rw [diff,sub_pos]
        exact gap.trans_le (by simpa using mul_le_mul_of_nonneg_left big cp.le)
      exact sub_pos.mp (pos_of_mul_pos_right key (sub_nonneg.mpr lt.le))
    have next : (L-P+ -H)^2 = C*P*L := by unfold P; linear_combination eq
    obtain ⟨dp,dl⟩ := ih L.toNat (by omega) (by rw [neg_sq]; exact gap) nonneg high next rfl
    rw [neg_dvd] at dp dl
    refine ⟨dl,?_⟩
    rw [show M = (C+2)*L-2*H-P by unfold P; ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right dl _) (dvd_mul_left _ _)) dp

/-- The sharp descent hypothesis on the primitive coordinates. -/
theorem gapOne {m H Z L M F v : ℕ} (lt : L < M) (cop : L.Coprime M)
    (diff : M = L+F) (form : F+H = m*Z)
    (sq : Z^2 = v*L*M) (small : H^2 < m^2*v) : H = 1 := by
  have e : (M : ℤ)-L+H = m*(Z : ℤ) := by
    have h₁ : (M : ℤ) = L+(F : ℤ) := by exact_mod_cast diff
    have h₂ : (F : ℤ)+H = m*(Z : ℤ) := by exact_mod_cast form
    linear_combination h₁+h₂
  have s : (Z : ℤ)^2 = v*(L : ℤ)*M := by exact_mod_cast sq
  have eq : ((M : ℤ)-L+H)^2 = (m : ℤ)^2*v*L*M := by rw [e,mul_pow,s]; ring
  obtain ⟨d₁,d₂⟩ := signedOffset (by exact_mod_cast small) (by omega) (by omega) eq
  exact Nat.eq_one_of_dvd_coprimes cop (Int.ofNat_dvd.mp d₁) (Int.ofNat_dvd.mp d₂)

/-- Two partial sums with different second terms. W and X are
ordinary denominators. Coprimality replaces primality. -/
structure Pair (p W X t u : ℕ) : Prop where
  hp : 0 < p
  hw : 0 < W
  hx : 0 < X
  ht : 0 < t
  lt : t < u
  cw : p.Coprime W
  cx : p.Coprime X
  balance : W*X*u+p*t*u*X = W*X*t+p*t*u*W

variable {p W X t u m z h : ℕ}

/-- The two raw differences have positive integer steps. -/
theorem steps (a : Pair p W X t u) :
    ∃ b e : ℕ, 0 < b ∧ 0 < e ∧ W = X+b ∧ u = t+p*e ∧ t*u*b = W*X*e := by
  obtain ⟨hp,hw,hx,ht,lt,cw,cx,eq⟩ := a
  have hu : 0 < u := by omega
  have xw : X < W := by
    have inc := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos hw hx)
    exact Nat.lt_of_mul_lt_mul_left (show p*t*u*X < p*t*u*W by omega)
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le xw.le
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le lt.le
  have h : W*X*r = p*t*u*b := by
    suffices W*X*t+p*t*u*X+W*X*r = W*X*t+p*t*u*X+p*t*u*b from Nat.add_left_cancel this
    calc
      _ = W*X*u+p*t*u*X := by rw [er]; ring
      _ = _ := eq
      _ = _ := by rw [eb]; ring
  have dr : p ∣ r := by
    apply (cw.mul_right cx).dvd_of_dvd_mul_left
    rw [h]
    exact ⟨t*u*b, by ring⟩
  obtain ⟨e,ee⟩ := dr
  have ep : 0 < e := Nat.pos_of_mul_pos_left (show 0 < p*e by omega)
  refine ⟨b,e,by omega,ep,eb,by omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [ee] at h
  linear_combination -h

/-- These coordinates use only the original partial sums.
F/Z is their common value and M,L are the reduced cross-products. -/
structure Coordinates (W X t u p g Z L M F v : ℕ) : Prop where
  posG : 0 < g
  posZ : 0 < Z
  posL : 0 < L
  posV : 0 < v
  lt : L < M
  cop : L.Coprime M
  left : t*X = L*g
  right : u*W = M*g
  diff : M = L+F
  square : Z^2 = v*L*M
  fracW : F*(W*t) = Z*(p*t+W)
  fracX : F*(X*u) = Z*(p*u+X)

/-- No common numerator or denominator has to be supplied. -/
theorem coordinates (a : Pair p W X t u) :
    ∃ Z L M F v : ℕ, Coordinates W X t u p ((t*X).gcd (u*W)) Z L M F v := by
  obtain ⟨b,e,hb,he,eb,ee,prod⟩ := steps a
  obtain ⟨hp,hw,hx,ht,lt,cw,cx,_⟩ := a
  have hu : 0 < u := by omega
  let g := (t*X).gcd (u*W)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht hx)
  obtain ⟨L,M,cop,el,em⟩ := Nat.exists_coprime (t*X) (u*W)
  change t*X = L*g at el
  change u*W = M*g at em
  have hl := Nat.pos_of_mul_pos_right (show 0 < L*g by rw [← el]; positivity)
  have diff : u*W = t*X+(W*p*e+t*b) := by rw [ee,eb]; ring
  have lm : L < M := by
    have pos : 0 < W*p*e+t*b := by positivity
    exact Nat.lt_of_mul_lt_mul_right (show L*g < M*g by omega)
  obtain ⟨F,ef⟩ := Nat.exists_eq_add_of_le lm.le
  have fg : F*g = W*p*e+t*b := by rw [el,em,ef,add_mul] at diff; omega
  have gz : g ∣ W*X*e := by
    rw [← prod]
    have d₁ : g ∣ t*(u*W) := by rw [em]; exact ⟨t*M,by ring⟩
    have d₂ : g ∣ u*(t*X) := by rw [el]; exact ⟨u*L,by ring⟩
    apply (Nat.dvd_add_iff_right d₂).mpr
    rw [show u*(t*X)+t*u*b = t*(u*W) by rw [eb]; ring]
    exact d₁
  obtain ⟨Z,ez⟩ := gz
  have hz := Nat.pos_of_mul_pos_left (show 0 < g*Z by rw [← ez]; positivity)
  refine ⟨Z,L,M,F,b*e,hg,hz,hl,by positivity,lm,cop,el,em,ef,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    calc
      _ = (g*Z)*(g*Z) := by ring
      _ = (t*u*b)*(W*X*e) := by rw [← ez,prod]
      _ = b*e*(t*X)*(u*W) := by ring
      _ = _ := by rw [el,em]; ring
  · apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc, mul_comm g F,fg,← mul_assoc g Z,← ez]
    calc
      _ = p*t*(W*X*e) + W*(t*u*b) := by rw [ee,eb]; ring
      _ = _ := by rw [prod]; ring
  · apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc,mul_comm g F,fg,← mul_assoc g Z,← ez]
    linear_combination X*prod


variable {g Z L M F v H : ℕ}

/-- A completion after cancelling p from the ordinary denominator.
The two other denominators are p*Z and p*t. -/
def Completed (m p Z W t : ℕ) : Prop :=
  m*Z*(W*t) = Z*(p*t+W)+W*t

/-- A weighted completion before reducing h/z. -/
def Weighted (m p h z W t : ℕ) : Prop :=
  m*z*(W*t) = z*(p*t+W)+h*(W*t)

namespace Coordinates

variable (c : Coordinates W X t u p g Z L M F v)

include c

theorem finish (hm : 2 ≤ m) (form : F+H = m*Z) (small : H^2 < m^2*v) :
    H = 1 ∧ m ∣ Z ∧ Completed m p Z W t ∧ Completed m p Z X u := by
  have one := gapOne c.lt c.cop c.diff form c.square small
  subst H
  have step : M = L+1*F := by rw [one_mul]; exact c.diff
  obtain ⟨_,d,_⟩ := EndpointVieta.primitive hm (by decide) c.posV c.posL c.lt
    form step c.square c.cop
  refine ⟨rfl,dvd_trans (Nat.dvd_mul_right _ _) d,?_,?_⟩
  · unfold Completed
    rw [← form,add_mul,one_mul,c.fracW]
  · unfold Completed
    rw [← form,add_mul,one_mul,c.fracX]

/-- A common factor in the numerator and denominator of the raw
remainder has its square inside v. -/
theorem squareFactor {k : ℕ} (form : F+H = m*Z) (d : k ∣ H) (e : k ∣ Z) :
    k^2 ∣ v := by
  have df : k ∣ F := (Nat.dvd_add_iff_left d).mpr (form ▸ dvd_mul_of_dvd_right e m)
  have kl : k.Coprime L := by
    have dl := Nat.gcd_dvd_right k L
    have dm : k.gcd L ∣ M := by
      rw [c.diff]
      exact dvd_add dl (dvd_trans (Nat.gcd_dvd_left _ _) df)
    exact Nat.eq_one_of_dvd_coprimes c.cop dl dm
  have km : k.Coprime M := by
    have dm := Nat.gcd_dvd_right k M
    have dl : k.gcd M ∣ L := by
      apply (Nat.dvd_add_iff_left (dvd_trans (Nat.gcd_dvd_left _ _) df)).mpr
      simpa only [c.diff] using dm
    exact Nat.eq_one_of_dvd_coprimes c.cop dl dm
  have sq := pow_dvd_pow_of_dvd e 2
  rw [c.square] at sq
  exact (kl.pow_left 2).dvd_of_dvd_mul_right ((km.pow_left 2).dvd_of_dvd_mul_right sq)

/-- A short reduced weight forces the strict signed-descent bound. -/
theorem weightBound (hh : 0 < h) (hz : 0 < z) (short : h < m*(h.gcd z))
    (form : F+H = m*Z) (ratio : H*z = h*Z) :
    H^2 < m^2*v := by
  obtain ⟨a,b,cop,ea,eb⟩ := Nat.exists_coprime h z
  have ha := Nat.pos_of_mul_pos_right (show 0 < a*h.gcd z by omega)
  have hb := Nat.pos_of_mul_pos_right (show 0 < b*h.gcd z by omega)
  have hg : 0 < h.gcd z := Nat.gcd_pos_of_pos_left _ hh
  have am : a < m := Nat.lt_of_mul_lt_mul_right (show a*h.gcd z < m*h.gcd z by omega)
  have hq : H*b = a*Z := by
    apply Nat.eq_of_mul_eq_mul_right hg
    linear_combination ratio - H*eb + Z*ea
  have da := cop.dvd_of_dvd_mul_right (show a ∣ H*b from ⟨Z,hq⟩)
  obtain ⟨k,ek⟩ := da
  have ez : Z = k*b := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [ek] at hq
    linear_combination -hq
  have kp := Nat.pos_of_mul_pos_right (show 0 < k*b by rw [← ez]; exact c.posZ)
  have dv := c.squareFactor form (show k ∣ H by rw [ek]; exact dvd_mul_left _ _) (show k ∣ Z by rw [ez]; exact dvd_mul_right _ _)
  rw [ek,mul_pow]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left am (by decide : 2 ≠ 0))
    (Nat.pow_pos kp)) (Nat.mul_le_mul_left _ (Nat.le_of_dvd c.posV dv))

/-- The product of the two cleared residuals detects precisely the
strict inequality for the signed descent. -/
theorem productBound {A B : ℕ} (form : F+H = m*Z)
    (ew : m*(W*t) = p*t+W+A) (ex : m*(X*u) = p*u+X+B)
    (short : A*B < m^2*g^2) : H^2 < m^2*v := by
  have l : Z*A = H*(W*t) := by
    linear_combination c.fracW - Z*ew - (W*t)*form
  have r : Z*B = H*(X*u) := by
    linear_combination c.fracX - Z*ex - (X*u)*form
  have eq : A*B*v = H^2*g^2 := by
    have pl := c.posL
    have pm := pl.trans c.lt
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos pl pm)
    calc
      _ = A*B*(v*L*M) := by ring
      _ = (Z*A)*(Z*B) := by rw [← c.square]; ring
      _ = H^2*((t*X)*(u*W)) := by rw [l,r]; ring
      _ = _ := by rw [c.left,c.right]; ring
  exact Nat.lt_of_mul_lt_mul_right (show H^2*g^2 < m^2*v*g^2 by
    rw [← eq,mul_right_comm (m^2) v]
    exact Nat.mul_lt_mul_of_pos_right short c.posV)

end Coordinates


/-- A constructive test with no preassigned weight. The two partial
sums are strictly below m. Their cleared errors need not be equal. -/
theorem ofResidualProduct {A B : ℕ} (a : Pair p W X t u) (hm : 2 ≤ m)
    (ew : m*(W*t) = p*t+W+A) (ex : m*(X*u) = p*u+X+B)
    (short : A*B < m^2*((t*X).gcd (u*W))^2) :
    ∃ Z : ℕ, 0 < Z ∧ m ∣ Z ∧ Completed m p Z W t ∧ Completed m p Z X u := by
  obtain ⟨Z,L,M,F,v,c⟩ := coordinates a
  have lo : F ≤ m*Z := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos a.hw a.ht)
    rw [c.fracW,mul_comm m Z,mul_assoc Z m,ew]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  obtain ⟨H,fm⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨_,dz,l,r⟩ := c.finish hm fm.symm (c.productBound fm.symm ew ex short)
  exact ⟨Z,c.posZ,dz,l,r⟩

/-- A reduced remainder of numerator less than m is necessarily
a reciprocal. The unreduced form h/z is accepted. -/
theorem ofWeightedPair (a : Pair p W X t u) (hm : 2 ≤ m) (hh : 0 < h) (hz : 0 < z)
    (short : h < m*(h.gcd z)) (eq : Weighted m p h z W t) :
    ∃ Z : ℕ, 0 < Z ∧ z = h*Z ∧ m ∣ Z ∧ Completed m p Z W t ∧ Completed m p Z X u := by
  obtain ⟨Z,L,M,F,v,c⟩ := coordinates a
  unfold Weighted at eq
  have sum : m*Z*z = F*z+h*Z := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos a.hw a.ht)
    linear_combination Z*eq - z*c.fracW
  have lo : F ≤ m*Z := Nat.le_of_mul_le_mul_right (by rw [sum]; omega) hz
  obtain ⟨H,fm⟩ := Nat.exists_eq_add_of_le lo
  have rel : H*z = h*Z := by rw [fm,add_mul] at sum; omega
  obtain ⟨one,dz,l,r⟩ := c.finish hm fm.symm (c.weightBound hh hz short fm.symm rel)
  rw [one,one_mul] at rel
  exact ⟨Z,c.posZ,rel,dz,l,r⟩

/-- Two weighted completions suffice. There is no need to provide
the reduced weight, the auxiliary divisors or the primitive pair. -/
theorem doubleCompletion (hm : 2 ≤ m) (hp : 0 < p) (hh : 0 < h) (hz : 0 < z)
    (hw : 0 < W) (hx : 0 < X) (ht : 0 < t) (lt : t < u)
    (cw : p.Coprime W) (cx : p.Coprime X)
    (short : h < m*(h.gcd z))
    (left : Weighted m p h z W t) (right : Weighted m p h z X u) :
    ∃ Z : ℕ, 0 < Z ∧ z = h*Z ∧ m ∣ Z ∧ Completed m p Z W t ∧ Completed m p Z X u := by
  refine ofWeightedPair ⟨hp,hw,hx,ht,lt,cw,cx,?_⟩ hm hh hz short left
  unfold Weighted at left right
  apply Nat.eq_of_mul_eq_mul_left hz
  linear_combination (W*t)*right - (X*u)*left

/-- Both recovered triples really are unit-fraction decompositions. -/
theorem decomposition (hp : 0 < p) (hw : 0 < W) (ht : 0 < t) (hz : 0 < Z)
    (ok : Completed 4 p Z W t) : Decomposition p W (p*Z) (p*t) := by
  unfold Completed at ok
  refine ⟨hw,Nat.mul_pos hp hz,Nat.mul_pos hp ht,?_⟩
  linear_combination p^2*ok

theorem orderedOfProduct {A B : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (a : Pair p W X t u)
    (ew : 4*(W*t) = p*t+W+A) (ex : 4*(X*u) = p*u+X+B)
    (short : A*B < 16*((t*X).gcd (u*W))^2) : OrderedTarget p := by
  obtain ⟨Z,hz,_,l,_⟩ := ofResidualProduct a (by decide : 2 ≤ 4) ew ex short
  exact (strictIffOrderedTarget hp.pos).mp (Order.strictOfPrimeDivisors r
    hp.eq_one_or_self_of_dvd (decomposition a.hp a.hw a.ht hz l))

theorem orderedOfWeighted (hp : p.Prime) (r : p % 4 = 1)
    (hh : 0 < h) (hz : 0 < z)
    (hw : 0 < W) (hx : 0 < X) (ht : 0 < t) (lt : t < u)
    (cw : ¬p ∣ W) (cx : ¬p ∣ X)
    (short : h < 4*(h.gcd z))
    (left : Weighted 4 p h z W t) (right : Weighted 4 p h z X u) : OrderedTarget p := by
  obtain ⟨Z,sz,_,_,l,_⟩ := doubleCompletion (by decide : 2 ≤ 4) hp.pos hh hz hw hx ht lt
    (hp.coprime_iff_not_dvd.mpr cw) (hp.coprime_iff_not_dvd.mpr cx) short left right
  exact (strictIffOrderedTarget hp.pos).mp (Order.strictOfPrimeDivisors r
    hp.eq_one_or_self_of_dvd (decomposition hp.pos hw ht sz l))

end ErdosStraus.WeightedCompletion
