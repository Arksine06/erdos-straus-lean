import MinusNine
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.ModEq

/-!
# Partial factors and square divisibility in the minus-nine construction

The two rows use the same ordinary denominator W = g Z. Both their
unweighted and weighted tests follow from a single multiplier lemma.
The recovery step uses the actual fraction (g d)/W in lowest terms.
-/

namespace ErdosStraus.PartialCarry

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p Q W m g Z u d B a k r c x y j L : ℕ}

/-- The multiplier h can be one, g, or any other integer. -/
theorem squareShift {h : ℕ} (cop : d.Coprime a) (eq : B+k*d = a*Z) :
    d ∣ h*B^2 ↔ d ∣ h*Z^2 := by
  have shift : d ∣ h*(B+k*d)^2 ↔ d ∣ h*B^2 := by
    rw [show h*(B+k*d)^2 = h*B^2 + d*(h*k*(2*B+k*d)) by ring]
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).symm
  rw [← shift,eq,mul_pow,show h*(a^2*Z^2) = a^2*(h*Z^2) by ring]
  exact ⟨(cop.pow_right 2).dvd_of_dvd_mul_left,fun dv => dvd_mul_of_dvd_right dv _⟩

theorem firstSquare {h : ℕ} (hg : 0 < g) (row : p+Q = 4*g*Z)
    (left : u*Q = 4*g*d+1) (right : u*p+1 = 4*g*B) :
    d ∣ h*B^2 ↔ d ∣ h*Z^2 := by
  have cop : d.Coprime u := by
    let e := Nat.gcd d u
    have dl : e ∣ 4*g*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_left d u) _
    have dr : e ∣ u*Q := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d u) _
    rw [left] at dr
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right dl).mpr dr)
  apply squareShift (k := 1) cop
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*g by positivity)
  have h' := congrArg (u * ·) row
  linarith only [left,right,h']

private theorem oddUnit (odd : d%2 = 1) : d.Coprime 4 :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ d)).symm.pow_right 2

theorem secondSquare {h : ℕ} (hg : 0 < g) (row : p+Q = 4*g*Z)
    (odd : d%2 = 1) (left : u*Q+4 = 3*g*d) (right : u*p = g*B+4) :
    d ∣ h*B^2 ↔ d ∣ h*Z^2 := by
  have cop : d.Coprime u := by
    let e := Nat.gcd d u
    have dl : e ∣ 3*g*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_left d u) _
    have dr : e ∣ u*Q := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d u) _
    rw [← left] at dl
    exact Nat.eq_one_of_dvd_coprimes (oddUnit odd) (Nat.gcd_dvd_left d u)
      ((Nat.dvd_add_iff_right dr).mpr dl)
  apply squareShift (k := 3) ((oddUnit odd).mul_right cop)
  apply Nat.eq_of_mul_eq_mul_left hg
  have h' := congrArg (u * ·) row
  linarith only [left,right,h']

/-- Keeping g in the square budget is equivalent to the entire square
divisibility test at the ordinary denominator. -/
theorem retainedSquare (hg : 0 < g) (eq : W = g*Z) :
    d ∣ g*Z^2 ↔ g*d ∣ W^2 := by
  rw [eq,mul_pow,show g^2*Z^2 = g*(g*Z^2) by ring]
  exact ⟨fun h => Nat.mul_dvd_mul_left _ h, Nat.dvd_of_mul_dvd_mul_left hg⟩

/-- The reduced numerator divides the common factor of r and W. -/
theorem reduceRatio (hw : 0 < W) (square : r ∣ W^2) :
    ∃ c x y : ℕ, 0 < c ∧ 0 < x ∧ 0 < y ∧ x.Coprime y ∧
      W = c*x*y ∧ r = c*x^2 := by
  obtain ⟨x,y,cop,hx,hy⟩ := Nat.exists_coprime r W
  let t := Nat.gcd r W
  change r = x*t at hx
  change W = y*t at hy
  have ht := Nat.pos_of_mul_pos_left (show 0 < y*t by omega)
  have hY := Nat.pos_of_mul_pos_right (show 0 < y*t by omega)
  have hX := Nat.pos_of_mul_pos_right (show 0 < x*t by
    rw [← hx]; exact Nat.pos_of_dvd_of_pos square (by positivity))
  have dv : x ∣ y^2*t := by
    apply Nat.dvd_of_mul_dvd_mul_right ht
    rw [← hx,show y^2*t*t = (y*t)^2 by ring,← hy]
    exact square
  obtain ⟨c,hc⟩ := (cop.pow_right 2).dvd_of_dvd_mul_left dv
  have pos := Nat.pos_of_mul_pos_left (show 0 < x*c by omega)
  exact ⟨c,x,y,pos,hX,hY,cop,by rw [hy,hc]; ring,by rw [hx,hc]; ring⟩

/-- Both types follow from the same cleared identity. -/
theorem recover {a b : ℕ} (hp : 0 < p) (row : 4*W = p+Q)
    (shape : W = c*x*y) (ha : 0 < a) (hb : 0 < b)
    (hit : a*b*(Q*j) = p*(b*x+a*y)) :
    Decomposition p W (a*j*c*y) (b*j*c*x) := by
  have hw : 0 < W := by omega
  have hcxy : 0 < c*x*y := by omega
  have hy := Nat.pos_of_mul_pos_left hcxy
  have hcx := Nat.pos_of_mul_pos_right hcxy
  have hx := Nat.pos_of_mul_pos_left hcx
  have hc := Nat.pos_of_mul_pos_right hcx
  have hj := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (show 0 < a*b*(Q*j) by rw [hit]; positivity))
  refine ⟨hw,by positivity,by positivity,?_⟩
  calc
    _ = (4*W)*(a*b)*j^2*c*(c*x*y) := by ring
    _ = W*(j*c*(a*b*(Q*j)))+p*((a*b)*j^2*c*(c*x*y)) := by rw [row,← shape]; ring
    _ = _ := by rw [hit]; ring

private theorem rowUnit (odd : Q%2 = 1) (factor : Q ∣ 3*p+16) (row : 4*W = p+Q) :
    Q.Coprime W := by
  let e := Nat.gcd Q W
  have dq : e ∣ Q := Nat.gcd_dvd_left Q W
  have dw : e ∣ W := Nat.gcd_dvd_right Q W
  have dp : e ∣ p := by
    apply (Nat.dvd_add_iff_left dq).mpr
    rw [← row]
    exact dvd_mul_of_dvd_right dw _
  have ds := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dp 3)).mpr (dvd_trans dq factor)
  exact Nat.eq_one_of_dvd_coprimes ((oddUnit odd).pow_right 2) dq ds

private theorem cancelRatio {a b : ℕ} (cop : Q.Coprime W)
    (shape : W = c*x*y) (num : r = c*x^2) (hit : Q ∣ a*r+b*W) :
    Q ∣ a*x+b*y := by
  have cx : Q.Coprime (c*x) := cop.of_dvd_right ⟨y,shape⟩
  apply cx.dvd_of_dvd_mul_left
  rw [num,shape,show a*(c*x^2)+b*(c*x*y) = c*x*(a*x+b*y) by ring] at hit
  exact hit

/-- The complete output retains the ordinary denominator and the reduced ratio. -/
def First (p Q W r : ℕ) : Prop :=
  ∃ c x y j : ℕ, x.Coprime y ∧ W = c*x*y ∧ r = c*x^2 ∧ Q*j = p*x+y ∧
    Decomposition p W (j*c*y) (p*j*c*x)

def Second (p Q W r : ℕ) : Prop :=
  ∃ c x y j : ℕ, x.Coprime y ∧ W = c*x*y ∧ r = c*x^2 ∧ Q*j = x+y ∧
    Decomposition p W (p*j*c*y) (p*j*c*x)

theorem firstOfSquare (hp : 0 < p) (odd : Q%2 = 1) (factor : Q ∣ 3*p+16)
    (row : 4*W = p+Q) (left : u*Q = 4*r+1) (square : r ∣ W^2) :
    First p Q W r := by
  obtain ⟨c,x,y,_,_,_,cop,shape,num⟩ := reduceRatio (by omega) square
  have h : Q ∣ p*r+1*W := by
    apply (oddUnit odd).dvd_of_dvd_mul_left
    refine ⟨p*u+1,?_⟩
    have e := congrArg (p * ·) left
    linarith only [row,e]
  have dv := cancelRatio (rowUnit odd factor row) shape num h
  rw [one_mul] at dv
  obtain ⟨j,eq⟩ := dv
  refine ⟨c,x,y,j,cop,shape,num,eq.symm,?_⟩
  simpa only [one_mul] using recover (a := 1) (b := p) (j := j)
    hp row shape (by decide) hp (by rw [← eq]; ring)

theorem secondOfSquare (hp : 0 < p) (cls : Q%6 = 5) (factor : Q ∣ 3*p+16)
    (row : 4*W = p+Q) (left : u*Q+4 = 3*r) (square : r ∣ W^2) :
    Second p Q W r := by
  obtain ⟨c,x,y,_,_,_,cop,shape,num⟩ := reduceRatio (by omega) square
  have h : Q ∣ 1*r+1*W := by
    have c3 := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ Q)
    have c12 : Q.Coprime 12 := (oddUnit (d := Q) (by omega)).mul_right c3.symm
    apply c12.dvd_of_dvd_mul_left
    obtain ⟨L,co⟩ := factor
    refine ⟨4*u+L+3,?_⟩
    linarith only [row,co,left]
  have dv := cancelRatio (rowUnit (by omega) factor row) shape num h
  simp only [one_mul] at dv
  obtain ⟨j,eq⟩ := dv
  exact ⟨c,x,y,j,cop,shape,num,eq.symm,recover hp row shape hp hp (by rw [← eq]; ring)⟩

theorem firstCarry (hp : 0 < p) (odd : Q%2 = 1) (factor : Q ∣ 3*p+16)
    (hg : 0 < g) (row : p+Q = 4*g*Z) (left : u*Q = 4*g*d+1)
    (right : u*p+1 = 4*g*B) (test : d ∣ g*B^2) :
    First p Q (g*Z) (g*d) := by
  have dv := (firstSquare hg row left right).mp test
  exact firstOfSquare hp odd factor (by rw [row]; ring) (u := u)
    (by rw [left]; ring) ((retainedSquare hg rfl).mp dv)

theorem secondCarry (hp : 0 < p) (cls : Q%6 = 5) (factor : Q ∣ 3*p+16)
    (hg : 0 < g) (row : p+Q = 4*g*Z) (odd : d%2 = 1) (left : u*Q+4 = 3*g*d)
    (right : u*p = g*B+4) (test : d ∣ g*B^2) :
    Second p Q (g*Z) (g*d) := by
  have dv := (secondSquare hg row odd left right).mp test
  exact secondOfSquare hp cls factor (by rw [row]; ring) (u := u)
    (by rw [left]; ring) ((retainedSquare hg rfl).mp dv)


theorem First.ordered (hp : p.Prime) (res : p%4 = 1) (h : First p Q W r) :
    OrderedTarget p := by
  obtain ⟨_,_,_,_,_,_,_,_,sol⟩ := h
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res hp.eq_one_or_self_of_dvd sol)

theorem Second.ordered (hp : p.Prime) (res : p%4 = 1) (h : Second p Q W r) :
    OrderedTarget p := by
  obtain ⟨_,_,_,_,_,_,_,_,sol⟩ := h
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res hp.eq_one_or_self_of_dvd sol)

theorem ordinary (hp : p.Prime) (res : p%4 = 1)
    (factor : Q ∣ 3*p+16) (row : 4*W = p+Q) : ¬p ∣ W := by
  intro h
  have dq : p ∣ Q := by
    apply (Nat.dvd_add_iff_right (dvd_refl p)).mpr
    rw [← row]
    exact dvd_mul_of_dvd_right h _
  have d16 := (Nat.dvd_add_iff_right (Nat.dvd_mul_left p 3)).mpr (dvd_trans dq factor)
  have hd : p ∣ 2^4 := d16
  have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd)
  have := hp.two_le
  omega

/-- In the first row the other ordinary denominator is also prime to p. -/
theorem First.exactType (hp : p.Prime) (unit : ¬p ∣ W) (h : First p Q W r) :
    ∃ Y T : ℕ, ¬p ∣ Y ∧ Decomposition p W Y (p*T) := by
  obtain ⟨c,x,y,j,_,shape,_,eq,sol⟩ := h
  rw [shape] at unit
  have uy : ¬p ∣ y := fun dy => unit (dvd_mul_of_dvd_right dy _)
  have uc : ¬p ∣ c := fun dc => unit (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _)
  have uj : ¬p ∣ j := by
    intro dj
    apply uy
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right p x)).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_right dj _
  refine ⟨j*c*y,j*c*x,?_,by rw [show p*(j*c*x) = p*j*c*x by ring]; exact sol⟩
  intro h
  exact uj ((hp.dvd_mul.mp ((hp.dvd_mul.mp h).resolve_right uy)).resolve_right uc)

/-- Data from the original shifts. Only congruences of p and Q are needed. -/
structure Input (p Q g : ℕ) : Prop where
  res : p%48 = 1
  cls : Q%48 = 47
  factor : Q ∣ 3*p+16
  left : g ∣ (Q+9)/8
  right : g ∣ p-9

namespace Input

variable (h : Input p Q g)
include h

theorem bound : 9 ≤ p ∧ 47 ≤ Q ∧ 0 < g := by
  have hi := Nat.le_of_dvd (by omega : 0 < 3*p+16) h.factor
  have cls := h.cls
  exact ⟨by omega,by omega,Nat.pos_of_dvd_of_pos h.left (by omega)⟩

theorem unit : g.Coprime 24 := by
  have cls := h.cls
  exact (ErdosStraus.MinusNine.mUnit (show 8*((Q+9)/8) = Q+9 by omega)
    (by omega) h.factor).of_dvd_left h.left

theorem shift : g ∣ Q+9 := by
  have cls := h.cls
  rw [show Q+9 = 8*((Q+9)/8) by omega]
  exact dvd_mul_of_dvd_right h.left _

theorem row :
    let Z := (p+Q)/(4*g)
    p+Q = 4*g*Z ∧ (p+Q)/4 = g*Z ∧ 3 ∣ Z := by
  have hp := h.bound.1
  have res := h.res
  have cls := h.cls
  have dv : 4*g ∣ p+Q := by
    apply ((h.unit.of_dvd_right (by decide : 4 ∣ 24)).symm).mul_dvd_of_dvd_of_dvd (by omega)
    rw [show p+Q = (p-9)+(Q+9) by omega]
    exact dvd_add h.right h.shift
  let Z := (p+Q)/(4*g)
  have e : p+Q = 4*g*Z := (Nat.mul_div_cancel' dv).symm
  refine ⟨e,Nat.div_eq_of_eq_mul_right (by decide : 0 < 4) (e.trans (mul_assoc _ _ _)),?_⟩
  have cg := (h.unit.of_dvd_right (by decide : 3 ∣ 24)).symm
  have c4 : Nat.Coprime 3 4 := by decide
  apply (c4.mul_right cg).dvd_of_dvd_mul_left
  rw [← e]
  omega

theorem firstData (mod4 : u%4 = 3) (modg : g ∣ 9*u+1) :
    let d := (u*Q-1)/(4*g)
    let B := (u*p+1)/(4*g)
    0 < d ∧ 0 < B ∧ u*Q = 4*g*d+1 ∧ u*p+1 = 4*g*B := by
  have res := h.res
  have cls := h.cls
  have cop := (h.unit.of_dvd_right (by decide : 4 ∣ 24)).symm
  have hi := Nat.mul_le_mul (show 3 ≤ u by omega) (show 47 ≤ Q by omega)
  have a : 4*g ∣ u*Q-1 := by
    apply cop.mul_dvd_of_dvd_of_dvd
    · have e := Nat.mul_mod u Q 4
      rw [mod4,show Q%4 = 3 by omega] at e
      omega
    · apply (Nat.dvd_add_iff_left modg).mpr
      rw [show u*Q-1+(9*u+1) = u*(Q+9) by rw [mul_add]; omega]
      exact dvd_mul_of_dvd_right h.shift _
  have b : 4*g ∣ u*p+1 := by
    apply cop.mul_dvd_of_dvd_of_dvd
    · have e := Nat.mul_mod u p 4
      rw [mod4,show p%4 = 1 by omega] at e
      omega
    · have ep : p-9+9=p := by have := h.bound.1; omega
      rw [show u*p+1 = u*(p-9)+(9*u+1) by
        rw [← add_assoc,mul_comm 9 u,← mul_add,ep]]
      exact dvd_add (dvd_mul_of_dvd_right h.right _) modg
  have ea := Nat.mul_div_cancel' a
  have eb := Nat.mul_div_cancel' b
  exact ⟨Nat.pos_of_mul_pos_left (show 0 < 4*g*((u*Q-1)/(4*g)) by omega),
    Nat.pos_of_mul_pos_left (show 0 < 4*g*((u*p+1)/(4*g)) by omega),by omega,eb.symm⟩

theorem secondData (mod6 : u%6 = 1) (modg : g ∣ 9*u-4) :
    let d := (u*Q+4)/(3*g)
    let B := (u*p-4)/g
    0 < d ∧ 0 < B ∧ d%2 = 1 ∧ u*Q+4 = 3*g*d ∧ u*p = g*B+4 := by
  have cls := h.cls
  have hi := Nat.mul_le_mul (show 1 ≤ u by omega) h.bound.1
  have a : 3*g ∣ u*Q+4 := by
    apply (h.unit.of_dvd_right (by decide : 3 ∣ 24)).symm.mul_dvd_of_dvd_of_dvd
    · have e := Nat.mul_mod u Q 3
      rw [show u%3 = 1 by omega,show Q%3 = 2 by omega] at e
      omega
    · apply (Nat.dvd_add_iff_left modg).mpr
      rw [show u*Q+4+(9*u-4) = u*(Q+9) by rw [mul_add]; omega]
      exact dvd_mul_of_dvd_right h.shift _
  have b : g ∣ u*p-4 := by
    have ep : p-9+9=p := by have := h.bound.1; omega
    rw [show u*p-4 = u*(p-9)+(9*u-4) by
      have e := congrArg (u * ·) ep
      rw [mul_add] at e
      omega]
    exact dvd_add (dvd_mul_of_dvd_right h.right _) modg
  have ea := Nat.mul_div_cancel' a
  have eb := Nat.mul_div_cancel' b
  have odd : ¬2 ∣ (u*Q+4)/(3*g) := by
    intro d2
    have e := dvd_mul_of_dvd_right d2 (3*g)
    rw [ea] at e
    have aux := Nat.mul_mod u Q 2
    rw [show u%2 = 1 by omega,show Q%2 = 1 by omega] at aux
    omega
  exact ⟨Nat.pos_of_mul_pos_left (show 0 < 3*g*((u*Q+4)/(3*g)) by omega),
    Nat.pos_of_mul_pos_left (show 0 < g*((u*p-4)/g) by omega),
    by omega,ea.symm,by omega⟩

end Input


/-- First row, including all quotient checks in terms of the input. -/
theorem Input.first (h : Input p Q g) (mod4 : u%4 = 3) (modg : g ∣ 9*u+1)
    (hit : (u*Q-1)/(4*g) ∣ g*((u*p+1)/(4*g))^2) :
    First p Q ((p+Q)/4) (g*((u*Q-1)/(4*g))) := by
  obtain ⟨_,_,left,right⟩ := h.firstData mod4 modg
  have cls := h.cls
  have hi := h.bound.1
  rw [h.row.2.1]
  exact firstCarry (by omega) (by omega) h.factor h.bound.2.2 h.row.1 left right hit

/-- Second row, including all quotient checks in terms of the input. -/
theorem Input.second (h : Input p Q g) (mod6 : u%6 = 1) (modg : g ∣ 9*u-4)
    (hit : (u*Q+4)/(3*g) ∣ g*((u*p-4)/g)^2) :
    Second p Q ((p+Q)/4) (g*((u*Q+4)/(3*g))) := by
  obtain ⟨_,_,odd,left,right⟩ := h.secondData mod6 modg
  have cls := h.cls
  have hi := h.bound.1
  rw [h.row.2.1]
  exact secondCarry (by omega) (by omega) h.factor h.bound.2.2 h.row.1 odd left right hit

/-- Either successful weighted test supplies the ordered target. -/
theorem Input.ordered (h : Input p Q g) (hp : p.Prime)
    (test : (u%4 = 3 ∧ g ∣ 9*u+1 ∧ (u*Q-1)/(4*g) ∣ g*((u*p+1)/(4*g))^2) ∨
      (u%6 = 1 ∧ g ∣ 9*u-4 ∧ (u*Q+4)/(3*g) ∣ g*((u*p-4)/g)^2)) : OrderedTarget p := by
  have res := h.res
  rcases test with ⟨cls,modg,hit⟩ | ⟨cls,modg,hit⟩
  · exact (h.first cls modg hit).ordered hp (by omega)
  · exact (h.second cls modg hit).ordered hp (by omega)

private theorem intCoprime {x y : ℕ} (h : x.Coprime y) :
    IsCoprime (x : ℤ) (y : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]
  exact h

private theorem gUnit (cls : Q%6 = 5) (co : 3*p+16 = Q*L) (row : p+Q = 4*g*Z) :
    Q.Coprime (12*g) := by
  have unit := rowUnit (show Q%2 = 1 by omega) ⟨L,co⟩
    (show 4*(g*Z) = p+Q by rw [row]; ring)
  have c3 := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ Q)
  have c12 : Q.Coprime 12 := (oddUnit (d := Q) (by omega)).mul_right c3.symm
  exact c12.mul_right (unit.of_dvd_right (Nat.dvd_mul_right g Z))

theorem firstEndpoint (cls : Q%6 = 5) (co : 3*p+16 = Q*L)
    (row : p+Q = 4*g*Z) (left : u*Q = 4*g*d+1) :
    Q.Coprime d ∧ ∃ J : ℤ, 3*(Z : ℤ) = 16*d+Q*J ∧
      4*(g : ℤ)*J+16*u = L+3 := by
  have cop : Q.Coprime d := by
    let e := Nat.gcd Q d
    have a : e ∣ u*Q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left Q d) _
    have b : e ∣ 4*g*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right Q d) _
    rw [left] at a
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right b).mpr a)
  have cg := (gUnit cls co row).of_dvd_right
    (show 4*g ∣ 12*g from ⟨3,by ring⟩)
  have eq : 4*g*(3*Z)+Q*(16*u) = Q*(L+3)+4*g*(16*d) := by
    linarith only [row,left,co]
  have e : 4*(g : ℤ)*(3*Z)+Q*(16*u) = Q*((L : ℤ)+3)+4*g*(16*d) := by
    exact_mod_cast eq
  have prod : (↑(4*g) : ℤ)*(3*Z-16*d) = Q*((L : ℤ)+3-16*u) := by
    push_cast
    linarith only [e]
  have dv : (Q : ℤ) ∣ 3*Z-16*d :=
    (intCoprime cg).dvd_of_dvd_mul_left ⟨_,prod⟩
  obtain ⟨J,hj⟩ := dv
  refine ⟨cop,J,by omega,?_⟩
  rw [hj] at prod
  push_cast at prod
  have hq : (Q : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hq
  linarith only [prod]

theorem secondEndpoint (cls : Q%6 = 5) (co : 3*p+16 = Q*L)
    (row : p+Q = 4*g*Z) (left : u*Q+4 = 3*g*d) :
    Q.Coprime d ∧ ∃ J : ℕ, 0 < J ∧ Z+d = Q*J ∧ 12*g*J = L+3+4*u := by
  have cop : Q.Coprime d := by
    let e := Nat.gcd Q d
    have a : e ∣ u*Q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left Q d) _
    have b : e ∣ 3*g*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right Q d) _
    rw [← left] at b
    exact Nat.eq_one_of_dvd_coprimes (oddUnit (d := Q) (by omega)) (Nat.gcd_dvd_left Q d)
      ((Nat.dvd_add_iff_right a).mpr b)
  have eq : 12*g*(Z+d) = Q*(L+3+4*u) := by linarith only [row,co,left]
  have dv : Q ∣ Z+d := (gUnit cls co row).dvd_of_dvd_mul_left ⟨_,eq⟩
  obtain ⟨J,e⟩ := dv
  rw [e] at eq
  have he : 12*g*J = L+3+4*u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Q by omega)
    linarith only [eq]
  exact ⟨cop,J,Nat.pos_of_mul_pos_left (show 0 < 12*g*J by omega),e,he⟩

theorem secondEndpointIff {h J : ℕ} (cop : Q.Coprime d) (eq : Z+d = Q*J) :
    d ∣ h*Z^2 ↔ d ∣ h*J^2 :=
  squareShift (k := 1) cop.symm (by simpa only [one_mul] using eq)

/-- The exact signed square error at J is a multiple of d, and of
9 d whenever 9 divides both d and 6 Z. -/
private theorem endpointTransport {h t : ℕ} {J : ℤ}
    (cop : (t*d).Coprime Q) (eq : 3*(Z : ℤ) = 16*d+Q*J)
    (div : (t : ℤ) ∣ 16*(d : ℤ)-6*Z) :
    t*d ∣ 9*(h*Z^2) ↔ (↑(t*d) : ℤ) ∣ h*J^2 := by
  obtain ⟨v,hv⟩ := div
  have err : (↑(t*d) : ℤ) ∣ (Q : ℤ)^2*(h*J^2)-((9*(h*Z^2) : ℕ) : ℤ) := by
    refine ⟨16*h*v,?_⟩
    push_cast
    rw [show (Q : ℤ)^2*(h*J^2) = h*(Q*J)^2 by ring,show (Q : ℤ)*J = 3*Z-16*d by omega]
    linear_combination 16*(h : ℤ)*d*hv
  rw [← Int.natCast_dvd_natCast]
  have unit := (intCoprime cop).pow_right (n := 2)
  constructor
  · intro dz
    apply unit.dvd_of_dvd_mul_left
    exact (dvd_sub_left dz).mp err
  · intro dj
    exact (dvd_sub_right (dvd_mul_of_dvd_right dj ((Q : ℤ)^2))).mp err

private theorem cancelNine {h : ℕ} (hz : 3 ∣ Z) (light : ¬ 9 ∣ d) :
    d ∣ 9*(h*Z^2) ↔ d ∣ h*Z^2 := by
  refine ⟨?_,fun x => dvd_mul_of_dvd_right x 9⟩
  intro hit
  have pr : Nat.Prime 3 := by decide
  by_cases e : 3 ∣ d
  · obtain ⟨w,rfl⟩ := e
    have cw : w.Coprime 3 := (pr.coprime_iff_not_dvd.mpr
      (by intro a; obtain ⟨v,hv⟩ := a; exact light ⟨v,by rw [hv]; ring⟩)).symm
    have hw : w ∣ 9*(h*Z^2) := dvd_trans (Nat.dvd_mul_left w 3) hit
    have hh : w ∣ h*Z^2 := (cw.pow_right 2).dvd_of_dvd_mul_left hw
    exact cw.symm.mul_dvd_of_dvd_of_dvd
      (dvd_mul_of_dvd_right (dvd_pow hz (by decide : 2 ≠ 0)) h) hh
  · have unit : d.Coprime 9 := (pr.coprime_iff_not_dvd.mpr e).symm.pow_right 2
    exact unit.dvd_of_dvd_mul_left hit

/-- The branch below valuation two uses only d, even if 3 divides d. -/
theorem firstEndpointLight {h : ℕ} {J : ℤ} (cop : Q.Coprime d)
    (eq : 3*(Z : ℤ) = 16*d+Q*J) (hz : 3 ∣ Z) (light : ¬ 9 ∣ d) :
    d ∣ h*Z^2 ↔ (d : ℤ) ∣ h*J^2 := by
  rw [← cancelNine hz light]
  simpa only [one_mul] using endpointTransport (h := h) (t := 1)
    (by simpa using cop.symm) eq (by simp)

/-- At valuation at least two the required modulus is 9 d. -/
theorem firstEndpointHeavy {h : ℕ} {J : ℤ} (cop : Q.Coprime d)
    (eq : 3*(Z : ℤ) = 16*d+Q*J) (hz : 3 ∣ Z) (heavy : 9 ∣ d) :
    d ∣ h*Z^2 ↔ 9*(d : ℤ) ∣ h*J^2 := by
  have c9 : Nat.Coprime 9 Q := cop.symm.of_dvd_left heavy
  have e := endpointTransport (h := h) (c9.mul_left cop.symm) eq (by omega)
  rw [show (9*d ∣ 9*(h*Z^2)) ↔ d ∣ h*Z^2 from
    ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9),fun dv => Nat.mul_dvd_mul_left _ dv⟩] at e
  simpa using e

namespace Input

variable (h : Input p Q g)
include h

private theorem nineInv : ∃ t < g, 9*t ≡ 1 [MOD g] := by
  have hg := h.bound.2.2
  by_cases small : g = 1
  · exact ⟨0,hg,by simp [small,Nat.ModEq]⟩
  have cop : Nat.Coprime 9 g := (h.unit.of_dvd_right (by decide : 3 ∣ 24)).symm.pow_left 2
  obtain ⟨t,lt,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop (by omega)
  exact ⟨t,lt,by unfold Nat.ModEq; rw [eq,Nat.mod_eq_of_lt (by omega : 1 < g)]⟩

/-- An arbitrarily chosen partial divisor has a first-row parameter
in its first period. -/
theorem firstParameter :
    ∃ u : ℕ, 0 < u ∧ u < 4*g ∧ u%4 = 3 ∧ g ∣ 9*u+1 := by
  obtain ⟨t,lt,inv⟩ := h.nineInv
  have cg := (h.unit.of_dvd_right (by decide : 4 ∣ 24)).symm
  let u := Nat.chineseRemainder cg 3 (g-t)
  have sm : u.val%4 = 3 := u.property.1
  have more := Nat.chineseRemainder_lt_mul cg 3 (g-t) (by decide) (by omega)
  refine ⟨u.val,by omega,more,sm,?_⟩
  have eq := (u.property.2.mul_left 9).add_right 1
  have inv' := inv.symm.add_left (9*(g-t))
  apply Nat.modEq_zero_iff_dvd.mp
  apply (eq.trans inv').trans
  rw [← mul_add,Nat.sub_add_cancel lt.le]
  exact Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left g 9)

/-- The second-row parameter is also positive and in its first period. -/
theorem secondParameter :
    ∃ u : ℕ, 0 < u ∧ u < 6*g ∧ u%6 = 1 ∧ g ∣ 9*u-4 := by
  obtain ⟨t,lt,inv⟩ := h.nineInv
  have cg := (h.unit.of_dvd_right (by decide : 6 ∣ 24)).symm
  let u := Nat.chineseRemainder cg 1 (4*t)
  have sm : u.val%6 = 1 := u.property.1
  have more := Nat.chineseRemainder_lt_mul cg 1 (4*t) (by decide) (by omega)
  refine ⟨u.val,by omega,more,sm,?_⟩
  apply (Nat.modEq_iff_dvd' (by omega : 4 ≤ 9*u.val)).mp
  symm
  apply (u.property.2.mul_left 9).trans
  rw [show 9*(4*t) = 4*(9*t) by ring]
  simpa using inv.mul_left 4

theorem firstMinimal {v : ℕ} (lt : u < 4*g) (cls : u%4 = 3) (dv : g ∣ 9*u+1)
    (alt : v%4 = 3) (other : g ∣ 9*v+1) : u ≤ v := by
  have cg := (h.unit.of_dvd_right (by decide : 4 ∣ 24)).symm
  have cg9 : g.Coprime 9 := (h.unit.of_dvd_right (by decide : 3 ∣ 24)).pow_right 2
  have eq : u ≡ v [MOD 4*g] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cg).mp
    refine ⟨cls.trans alt.symm,Nat.ModEq.cancel_left_of_coprime cg9 ?_⟩
    exact Nat.ModEq.add_right_cancel' 1
      ((Nat.modEq_zero_iff_dvd.mpr dv).trans (Nat.modEq_zero_iff_dvd.mpr other).symm)
  by_contra! sm
  exact sm.ne (eq.eq_of_lt_of_lt lt (sm.trans lt)).symm

theorem secondMinimal {v : ℕ} (lt : u < 6*g) (cls : u%6 = 1) (dv : g ∣ 9*u-4)
    (alt : v%6 = 1) (other : g ∣ 9*v-4) : u ≤ v := by
  have cg := (h.unit.of_dvd_right (by decide : 6 ∣ 24)).symm
  have cg9 : g.Coprime 9 := (h.unit.of_dvd_right (by decide : 3 ∣ 24)).pow_right 2
  have eq : u ≡ v [MOD 6*g] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cg).mp
    refine ⟨cls.trans alt.symm,Nat.ModEq.cancel_left_of_coprime cg9 ?_⟩
    exact ((Nat.modEq_iff_dvd' (by omega : 4 ≤ 9*u)).mpr dv).symm.trans
      ((Nat.modEq_iff_dvd' (by omega : 4 ≤ 9*v)).mpr other)
  by_contra! sm
  exact sm.ne (eq.eq_of_lt_of_lt lt (sm.trans lt)).symm

end Input


/-- The endpoints are coupled through a positive index at most 21.
This includes the signed case in which the first endpoint is negative. -/
theorem coupling {v e J₂ : ℕ} {J₁ : ℤ} (cls : Q%6 = 5)
    (co : 3*p+16 = Q*L) (row : p+Q = 4*g*Z)
    (first : u*Q = 4*g*d+1) (second : v*Q+4 = 3*g*e)
    (small : u < 4*g) (small' : v < 6*g)
    (eq₁ : 4*(g : ℤ)*J₁+16*u = L+3) (eq₂ : 12*g*J₂ = L+3+4*v) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧ 4*u+v = g*k ∧ 16*d+3*e = k*Q ∧
      3*(J₂ : ℤ)-J₁ = k ∧ Nat.gcd d e ∣ k ∧ Int.gcd J₁ J₂ ∣ k := by
  have hg : 0 < g := by omega
  have hu := Nat.pos_of_mul_pos_right (show 0 < u*Q by omega)
  have main : (4*u+v)*Q = g*(16*d+3*e) := by linarith only [first,second]
  have unit := ((gUnit cls co row).of_dvd_right (Nat.dvd_mul_left g 12)).symm
  have dv : g ∣ 4*u+v := unit.dvd_of_dvd_mul_right ⟨_,main⟩
  obtain ⟨k,hk⟩ := dv
  have pos := Nat.pos_of_mul_pos_left (show 0 < g*k by omega)
  have hi : k < 22 := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    omega
  have he : 16*d+3*e = k*Q := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← main,← mul_assoc,← hk]
  have hj : 3*(J₂ : ℤ)-J₁ = k := by
    have e₂ : 12*(g : ℤ)*J₂ = L+3+4*(v : ℤ) := by exact_mod_cast eq₂
    have ek : 4*(u : ℤ)+v = g*(k : ℤ) := by exact_mod_cast hk
    apply mul_left_cancel₀ (show 4*(g : ℤ) ≠ 0 by positivity)
    linarith only [eq₁,e₂,ek]
  refine ⟨k,pos,by omega,hk,he,hj,?_,?_⟩
  · have cop := (firstEndpoint cls co row first).1
    apply (cop.symm.of_dvd_left (Nat.gcd_dvd_left d e)).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left d e) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right d e) _)
  · rw [← Int.natCast_dvd_natCast,← hj]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right J₁ J₂) _) (Int.gcd_dvd_left J₁ J₂)

/-- The first endpoint zero is already covered by the original row. -/
theorem endpointZero (row : p+Q = 4*g*Z) (hz : 3 ∣ Z) (eq : 3*Z = 16*d) :
    192 ∣ p+Q := by
  have dv : 48 ∣ Z := by omega
  obtain ⟨n,h⟩ := dv
  exact ⟨g*n,by rw [row,h]; ring⟩

end ErdosStraus.PartialCarry
