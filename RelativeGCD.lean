import UpstreamTarget
import GeneralAnchor
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# From a sum of three unit fractions to the two difference coordinates

A gcd argument on the first two reduced denominators gives the full
relative-gcd decomposition without a valuation argument. The input
is allowed to have repeated denominators.
-/

namespace ErdosStraus.RelativeGCD

variable {m n x y z A B D r s t a b c f : ℕ}

structure Triple (m n x y z : ℕ) : Prop where
  pm : 0 < m
  pn : 0 < n
  px : 0 < x
  xy : x ≤ y
  yz : y ≤ z
  clear : m*(x*y*z) = n*(y*z+x*z+x*y)

theorem tripleIff (hm : 0 < m) (hn : 0 < n) (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z) :
    Triple m n x y z ↔ (m : ℚ)/n = 1/x+1/y+1/z := by
  have hy := hx.trans_le xy
  have hz := hy.trans_le yz
  have en : (n : ℚ) ≠ 0 := by positivity
  have ex : (x : ℚ) ≠ 0 := by positivity
  have ey : (y : ℚ) ≠ 0 := by positivity
  have ez : (z : ℚ) ≠ 0 := by positivity
  constructor
  · intro h
    have eq : (m : ℚ)*(x*y*(z : ℚ)) = n*((y : ℚ)*z+x*z+x*y) := by exact_mod_cast h.clear
    field_simp [en,ex,ey,ez]
    linear_combination eq
  · intro h
    field_simp [en,ex,ey,ez] at h
    have eq : (m : ℚ)*(x*y*(z : ℚ)) = n*((y : ℚ)*z+x*z+x*y) := by linear_combination h
    exact ⟨hm,hn,hx,xy,yz,by exact_mod_cast eq⟩

def numerator (x n : ℕ) := n / x.gcd n
def reduced (x n : ℕ) := x / x.gcd n

private theorem part (hx : 0 < x) (hn : 0 < n) :
    0 < numerator x n ∧ 0 < reduced x n ∧ numerator x n ∣ n ∧
    (reduced x n).Coprime (numerator x n) ∧ n*reduced x n = x*numerator x n := by
  have hg := Nat.gcd_pos_of_pos_left n hx
  have ex : x.gcd n*reduced x n = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have en : x.gcd n*numerator x n = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨Nat.pos_of_mul_pos_left (show 0 < x.gcd n*numerator x n by rw [en]; exact hn),
    Nat.pos_of_mul_pos_left (show 0 < x.gcd n*reduced x n by rw [ex]; exact hx),
    ⟨x.gcd n,en.symm.trans (mul_comm _ _)⟩,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [show x.gcd n*(n*reduced x n) = n*(x.gcd n*reduced x n) by ring,ex,
    show x.gcd n*(x*numerator x n) = x*(x.gcd n*numerator x n) by ring,en,mul_comm]

/-- Reducing the input fraction preserves every solution. -/
theorem Triple.reduce (h : Triple m n x y z) :
    Triple (reduced m n) (numerator m n) x y z ∧
    (reduced m n).Coprime (numerator m n) ∧ numerator m n ≤ n ∧
    n*reduced m n = m*numerator m n := by
  obtain ⟨pn,pm,dv,cop,eq⟩ := part h.pm h.pn
  refine ⟨⟨pm,pn,h.px,h.xy,h.yz,?_⟩,cop,Nat.le_of_dvd h.pn dv,eq⟩
  apply Nat.eq_of_mul_eq_mul_left h.pn
  rw [← mul_assoc,eq,show m*numerator m n*(x*y*z) = numerator m n*(m*(x*y*z)) by ring,
    h.clear]
  ring

structure Normal (m A B D r s t : ℕ) : Prop where
  pm : 0 < m
  pA : 0 < A
  pB : 0 < B
  pD : 0 < D
  pr : 0 < r
  ps : 0 < s
  pt : 0 < t
  rA : r.Coprime A
  sB : s.Coprime B
  tD : t.Coprime D
  clear : m*(r*s*t) = A*s*t+B*r*t+D*r*s
  first : B*r ≤ A*s
  last : D*s ≤ B*t

private theorem compare (hx : 0 < x) (xy : x ≤ y)
    (ex : n*r = x*A) (ey : n*s = y*B) : B*r ≤ A*s := by
  apply Nat.le_of_mul_le_mul_left _ hx
  calc
    _ ≤ y*(B*r) := Nat.mul_le_mul_right _ xy
    _ = (y*B)*r := by ring
    _ = n*r*s := by rw [← ey]; ring
    _ = _ := by rw [ex]; ring

theorem Triple.normal (h : Triple m n x y z) :
    Normal m (numerator x n) (numerator y n) (numerator z n)
      (reduced x n) (reduced y n) (reduced z n) := by
  have hy := h.px.trans_le h.xy
  have hz := hy.trans_le h.yz
  obtain ⟨pa,pr,_,ra,ex⟩ := part h.px h.pn
  obtain ⟨pb,ps,_,sb,ey⟩ := part hy h.pn
  obtain ⟨pd,pt,_,td,ez⟩ := part hz h.pn
  refine ⟨h.pm,pa,pb,pd,pr,ps,pt,ra,sb,td,?_,compare h.px h.xy ex ey,compare hy h.yz ey ez⟩
  let r := reduced x n
  let s := reduced y n
  let t := reduced z n
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos h.px hy) hz)
  calc
    _ = m*(x*y*z)*(r*s*t) := by unfold r s t; ring
    _ = (n*r)*(y*z*s*t)+(n*s)*(x*z*r*t)+(n*t)*(x*y*r*s) := by rw [h.clear]; ring
    _ = _ := by unfold r s t; rw [ex,ey,ez]; ring

structure Relative (r s t a b c f : ℕ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  pf : 0 < f
  er : r = a*c*f
  es : s = b*c*f
  et : t = a*b*c
  ab : a.Coprime b
  af : a.Coprime f
  bf : b.Coprime f

/-- Removing just the gcd of r and s already gives two opposite
divisibilities for the third denominator. -/
theorem Normal.split (h : Normal m A B D r s t)
    {w : ℕ} (hw : 0 < w) (er : r = a*w) (es : s = b*w) (cop : a.Coprime b) :
    a*b ∣ t ∧ t ∣ a*b*w := by
  have e : m*a*b*w*t = A*b*t+B*a*t+D*(a*b*w) := by
    have eq := h.clear
    rw [er,es] at eq
    apply Nat.eq_of_mul_eq_mul_left hw
    linarith only [eq]
  have ax := h.rA.of_dvd_left (show a ∣ r from ⟨_,er⟩)
  have by' := h.sB.of_dvd_left (show b ∣ s from ⟨_,es⟩)
  have at' : a ∣ t := by
    apply (ax.mul_right cop).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (show a ∣ B*a*t from ⟨B*t,by ring⟩)).mpr
    apply (Nat.dvd_add_iff_left (show a ∣ D*(a*b*w) from ⟨D*b*w,by ring⟩)).mpr
    rw [← e]
    exact ⟨m*b*w*t,by ring⟩
  have bt : b ∣ t := by
    apply (by'.mul_right cop.symm).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_right (show b ∣ A*b*t from ⟨A*t,by ring⟩)).mpr
    apply (Nat.dvd_add_iff_left (show b ∣ D*(a*b*w) from ⟨D*a*w,by ring⟩)).mpr
    rw [← e]
    exact ⟨m*a*w*t,by ring⟩
  refine ⟨cop.mul_dvd_of_dvd_of_dvd at' bt,h.tD.dvd_of_dvd_mul_left ?_⟩
  apply (Nat.dvd_add_iff_right (dvd_add (Nat.dvd_mul_left t (A*b))
    (Nat.dvd_mul_left t (B*a)))).mpr
  rw [← e]
  exact Nat.dvd_mul_left t _

theorem Normal.equation (h : Normal m A B D r s t)
    (er : r = a*c*f) (es : s = b*c*f) (et : t = a*b*c) :
    m*a*b*c*f = A*b+B*a+D*f := by
  have pc := Nat.pos_of_mul_pos_left (show 0 < a*b*c by rw [← et]; exact h.pt)
  have pf := Nat.pos_of_mul_pos_left (show 0 < a*c*f by rw [← er]; exact h.pr)
  have pab := Nat.pos_of_mul_pos_right (show 0 < a*b*c by rw [← et]; exact h.pt)
  have eq := h.clear
  rw [er,es,et] at eq
  apply Nat.eq_of_mul_eq_mul_left (show 0 < a*b*c^2*f by positivity)
  linarith only [eq]

theorem Normal.relative (h : Normal m A B D r s t) :
    ∃ a b c f, Relative r s t a b c f := by
  obtain ⟨a,b,ab,er,es⟩ := Nat.exists_coprime r s
  let w := Nat.gcd r s
  change r = a*w at er
  change s = b*w at es
  have hw : 0 < w := Nat.gcd_pos_of_pos_left _ h.pr
  have pa := Nat.pos_of_mul_pos_right (show 0 < a*w by rw [← er]; exact h.pr)
  have pb := Nat.pos_of_mul_pos_right (show 0 < b*w by rw [← es]; exact h.ps)
  obtain ⟨⟨c,et⟩,dv⟩ := h.split hw er es ab
  have pc := Nat.pos_of_mul_pos_left (show 0 < a*b*c by rw [← et]; exact h.pt)
  rw [et] at dv
  obtain ⟨f,ew⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos pa pb) dv
  have pf := Nat.pos_of_mul_pos_left (show 0 < c*f by omega)
  have ax := h.rA.of_dvd_left (show a ∣ r from ⟨_,er⟩)
  have by' := h.sB.of_dvd_left (show b ∣ s from ⟨_,es⟩)
  rw [ew,← mul_assoc] at er es
  have e := h.equation er es et
  refine ⟨a,b,c,f,pa,pb,pc,pf,er,es,et,ab,?_,?_⟩
  · have left := Nat.gcd_dvd_left a f
    have right := Nat.gcd_dvd_right a f
    apply Nat.eq_one_of_dvd_coprimes (ax.mul_right ab) left
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right left B)).mpr
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right right D)).mpr
    rw [← e]
    exact dvd_mul_of_dvd_right right _
  · have left := Nat.gcd_dvd_left b f
    have right := Nat.gcd_dvd_right b f
    apply Nat.eq_one_of_dvd_coprimes (by'.mul_right ab.symm) left
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right left A)).mpr
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right right D)).mpr
    rw [← e]
    exact dvd_mul_of_dvd_right right _

theorem Relative.gcdPair (v : Relative r s t a b c f) : Nat.gcd r s = c*f := by
  rw [v.er,v.es,mul_assoc,mul_assoc b,Nat.gcd_mul_right,v.ab.gcd_eq_one,one_mul]

theorem Relative.gcdTriple (v : Relative r s t a b c f) :
    Nat.gcd (Nat.gcd r s) t = c := by
  rw [v.gcdPair,v.et,mul_comm (a*b) c,Nat.gcd_mul_left,
    (v.af.symm.mul_right v.bf.symm).gcd_eq_one,mul_one]

theorem Relative.unique {a' b' c' f' : ℕ}
    (v : Relative r s t a b c f) (w : Relative r s t a' b' c' f') :
    a = a' ∧ b = b' ∧ c = c' ∧ f = f' := by
  have ec := v.gcdTriple.symm.trans w.gcdTriple
  subst c'
  have ef := Nat.eq_of_mul_eq_mul_left v.pc (v.gcdPair.symm.trans w.gcdPair)
  subst f'
  have div := Nat.mul_pos v.pc v.pf
  exact ⟨Nat.eq_of_mul_eq_mul_right div (by rw [← mul_assoc,← mul_assoc,← v.er,← w.er]),
    Nat.eq_of_mul_eq_mul_right div (by rw [← mul_assoc,← mul_assoc,← v.es,← w.es]),rfl,rfl⟩


open ErdosStraus.GeneralAnchor

def Normal.data (h : Normal m A B D r s t) (cop : m.Coprime B) : Data :=
  ⟨m,A,B,D,h.pm,h.pA,h.pB,h.pD,cop⟩

/-- Equation (1), including the inequalities inherited from the order
of the original denominators. -/
theorem Normal.ordered (h : Normal m A B D r s t) (v : Relative r s t a b c f) :
    m*a*b*c*f = A*b+B*a+D*f ∧ B*a ≤ A*b ∧ D*f ≤ B*a := by
  refine ⟨h.equation v.er v.es v.et,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos v.pc v.pf)
    have e := h.first
    rw [v.er,v.es] at e
    linarith only [e]
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos v.pb v.pc)
    have e := h.last
    rw [v.es,v.et] at e
    linarith only [e]

/-- A certificate retains the three reduced denominators, their
relative gcds, and the order needed for the size inequalities. -/
structure Certificate (R : Data) (r s t a : ℕ) (w : Point R a) : Prop where
  relative : Relative r s t a w.b w.c w.f
  equation : R.m*a*w.b*w.c*w.f = R.A*w.b+R.B*a+R.D*w.f
  order₁ : R.B*a ≤ R.A*w.b
  order₂ : R.D*w.f ≤ R.B*a

theorem Normal.toPoint (h : Normal m A B D r s t) (cop : m.Coprime B)
    (v : Relative r s t a b c f) :
    ∃ w : Point (h.data cop) a, Certificate (h.data cop) r s t a w := by
  obtain ⟨eq,ord,ord'⟩ := h.ordered v
  have hi : A < m*a*c*f := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    linarith only [eq,Nat.mul_pos h.pB v.pa,Nat.zero_le (D*f)]
  have hj : D < m*a*b*c := by
    apply Nat.lt_of_mul_lt_mul_right (a := f)
    linarith only [eq,Nat.mul_pos h.pA v.pb,Nat.zero_le (B*a)]
  let Q := m*a*c*f-A
  let T := m*a*b*c-D
  have rowQ : Q+A = m*a*c*f := by unfold Q; omega
  have rowT : T+D = m*a*b*c := by unfold T; omega
  have qeq : Q*b = B*a+D*f := by
    have e := congrArg (· * b) rowQ
    linarith only [eq,e]
  have prod : Q*T = A*D+m*B*c*a^2 := by
    have e₁ := congrArg (m*a*c * ·) qeq
    have e₂ := congrArg (Q * ·) rowT
    have e₃ := congrArg (D * ·) rowQ
    linarith only [e₁,e₂,e₃]
  have aA := h.rA.of_dvd_left (show a ∣ r from ⟨c*f,by rw [v.er]; ring⟩)
  have aD := h.tD.of_dvd_left (show a ∣ t from ⟨b*c,by rw [v.et]; ring⟩)
  have bB := h.sB.of_dvd_left (show b ∣ s from ⟨c*f,by rw [v.es]; ring⟩)
  have fB := h.sB.of_dvd_left (show f ∣ s from ⟨b*c,by rw [v.es]; ring⟩)
  let w : Point (h.data cop) a :=
    ⟨b,c,f,Q,T,by omega,by omega,rowQ,rowT,prod,aA,aD,bB,fB⟩
  exact ⟨w,v,eq,ord,ord'⟩

/-- From the original triple to a point admissible in the counting
theorems. The input fraction is assumed reduced here. -/
theorem Triple.toPoint (h : Triple m n x y z) (cop : m.Coprime n) :
    ∃ (R : Data) (a : ℕ) (w : Point R a),
      R.m = m ∧ R.A = numerator x n ∧ R.B = numerator y n ∧ R.D = numerator z n ∧
      R.A ∣ n ∧ R.B ∣ n ∧ R.D ∣ n ∧
      Certificate R (reduced x n) (reduced y n) (reduced z n) a w := by
  have hy := h.px.trans_le h.xy
  have hz := hy.trans_le h.yz
  have dx := (part h.px h.pn).2.2.1
  have dy := (part hy h.pn).2.2.1
  have dz := (part hz h.pn).2.2.1
  obtain ⟨a,b,c,f,v⟩ := h.normal.relative
  have unit := cop.of_dvd_right dy
  obtain ⟨w,hw⟩ := h.normal.toPoint unit v
  exact ⟨h.normal.data unit,a,w,rfl,rfl,rfl,rfl,dx,dy,dz,hw⟩

namespace Certificate

variable {R : Data} {w : Point R a} (h : Certificate R r s t a w)
include h

theorem firstBounds :
    R.A < R.m*a*w.c*w.f ∧ R.m*a*w.c*w.f ≤ 3*R.A ∧
      w.Q ≤ 2*R.A ∧ w.b ≤ 2*R.B*a := by
  have bound : w.Q ≤ 2*R.A := by
    apply Nat.le_of_mul_le_mul_right _ h.relative.pb
    linarith only [w.equationQ,h.order₁,h.order₂]
  have low := w.posQ
  have row := w.rowQ
  refine ⟨by omega,by omega,bound,?_⟩
  have hi := Nat.mul_le_mul_right w.b (show 1 ≤ w.Q from w.posQ)
  linarith only [hi,h.order₂,w.equationQ]

omit h in
/-- Equations (2), including the exact quotient of the weighted sum. -/
theorem equations :
    w.Q*w.b = R.B*a+R.D*w.f ∧ w.T*w.f = R.A*w.b+R.B*a ∧
    w.Q*w.T = R.A*R.D+R.m*R.B*w.c*a^2 ∧
    R.A*w.T+R.D*w.Q+2*R.A*R.D = R.m*a^2*w.c*(R.m*w.b*w.c*w.f-R.B) := by
  refine ⟨w.equationQ,w.equationT,w.prod,?_⟩
  have eq : R.A*w.T+R.D*w.Q+2*R.A*R.D+(R.m*a^2*w.c)*R.B =
      (w.Q+R.A)*(w.T+R.D) := by linarith only [w.prod]
  rw [w.rowQ,w.rowT] at eq
  rw [Nat.mul_sub]
  have key : (R.m*a^2*w.c)*(R.m*w.b*w.c*w.f) =
      R.A*w.T+R.D*w.Q+2*R.A*R.D+(R.m*a^2*w.c)*R.B := by
    rw [eq]
    ring
  rw [key,Nat.add_sub_cancel]

/-- Strictness in (3) comes from the positivity of Q. -/
theorem productBound :
    R.A*R.D < R.m*R.B*w.c*a^2 ∧ w.Q*w.T < 2*R.m*R.B*w.c*a^2 := by
  have e : R.A*R.D < R.m*R.B*w.c*a^2 := by
    calc
      _ < R.m*a*w.c*w.f*R.D := Nat.mul_lt_mul_of_pos_right h.firstBounds.1 R.posD
      _ = R.m*a*w.c*(R.D*w.f) := by ring
      _ ≤ R.m*a*w.c*(R.B*a) := Nat.mul_le_mul_left _ h.order₂
      _ = _ := by ring
  exact ⟨e,by rw [w.prod]; linarith only [e]⟩


/-- Polynomial bounds on every factor required in the parameterization. -/
theorem parameterBounds (hn : 0 < n) (da : R.A ∣ n) (db : R.B ∣ n) :
    a ≤ 3*n ∧ w.c ≤ 3*n ∧ w.f ≤ 3*n ∧ w.b ≤ 6*n^2 := by
  have ha := Nat.le_of_dvd hn da
  have hb := Nat.le_of_dvd hn db
  let M := R.m*a*w.c*w.f
  have pm : 0 < M := Nat.mul_pos w.posMac h.relative.pf
  have bound : M ≤ 3*n := h.firstBounds.2.1.trans (Nat.mul_le_mul_left 3 ha)
  have pa : a ≤ 3*n := (Nat.le_of_dvd pm
    (show a ∣ M from ⟨R.m*w.c*w.f,by unfold M; ring⟩)).trans bound
  have pc : w.c ≤ 3*n := (Nat.le_of_dvd pm
    (show w.c ∣ M from ⟨R.m*a*w.f,by unfold M; ring⟩)).trans bound
  have pf : w.f ≤ 3*n := (Nat.le_of_dvd pm (Nat.dvd_mul_left w.f _)).trans bound
  refine ⟨pa,pc,pf,h.firstBounds.2.2.2.trans ?_⟩
  calc
    _ ≤ 2*n*(3*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) pa
    _ = _ := by ring

end Certificate

theorem Triple.smallNumerator (h : Triple m n x y z) : m ≤ 3*n := by
  have hy := h.px.trans_le h.xy
  have hz := hy.trans_le h.yz
  have h₁ := Nat.mul_le_mul_right (y*z) (show 1 ≤ x from h.px)
  have h₂ := Nat.mul_le_mul_right (x*z) (show 1 ≤ y from hy)
  have h₃ := Nat.mul_le_mul_right (x*y) (show 1 ≤ z from hz)
  have he : y*z+x*z+x*y ≤ 3*(x*y*z) := by linarith only [h₁,h₂,h₃]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos h.px hy) hz)
  rw [h.clear]
  exact (Nat.mul_le_mul_left n he).trans_eq (by ring)

theorem reconstruct (hx : 0 < x) (hn : 0 < n) :
    x = (n/numerator x n)*reduced x n := by
  obtain ⟨pos,_,dv,_,eq⟩ := part hx hn
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [← eq,show n/numerator x n*reduced x n*numerator x n =
    (numerator x n*(n/numerator x n))*reduced x n by ring,Nat.mul_div_cancel' dv]

/-- A complete bridge to the counting lemmas. The identities for x, y
and z show why the same pattern and point cannot encode two triples. -/
theorem fromRational (hm : 0 < m) (hn : 0 < n) (cop : m.Coprime n)
    (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z)
    (eq : (m : ℚ)/n = 1/x+1/y+1/z) :
    ∃ (R : Data) (a : ℕ) (w : Point R a),
      R.m = m ∧ R.A ∣ n ∧ R.B ∣ n ∧ R.D ∣ n ∧
      Certificate R (reduced x n) (reduced y n) (reduced z n) a w ∧
      x = (n/R.A)*(a*w.c*w.f) ∧ y = (n/R.B)*(w.b*w.c*w.f) ∧ z = (n/R.D)*(a*w.b*w.c) := by
  have h := (tripleIff hm hn hx xy yz).mpr eq
  obtain ⟨R,a,w,em,ea,eb,ed,da,db,dd,cert⟩ := h.toPoint cop
  have hy := hx.trans_le xy
  have hz := hy.trans_le yz
  refine ⟨R,a,w,em,da,db,dd,cert,?_,?_,?_⟩
  · rw [ea,← cert.relative.er]
    exact reconstruct hx hn
  · rw [eb,← cert.relative.es]
    exact reconstruct hy hn
  · rw [ed,← cert.relative.et]
    exact reconstruct hz hn

end ErdosStraus.RelativeGCD
