import UpstreamTarget
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The minus-nine transfer for a factor of three times the input plus sixteen

The main construction does not assume primality of the input or the factor.
The two divisibility equivalences separate the required residue hypotheses.
The fixed-factor second-type test includes its unique exceptional factor.
-/

namespace ErdosStraus.MinusNine

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p q m L Y D b a k n t Q u : ℕ}

private theorem threeUnit (factor : q ∣ 3*p+16) : q.Coprime 3 := by
  have h : ¬ 3 ∣ q := fun e => by have := dvd_trans e factor; omega
  exact ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h).symm

private theorem mThree (link : 8*m = q+9) (factor : q ∣ 3*p+16) :
    m.Coprime 3 := by
  have h : ¬ 3 ∣ m := by
    intro e
    have q3 : 3 ∣ q := by omega
    have := dvd_trans q3 factor
    omega
  exact ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h).symm

private theorem mTwo (link : 8*m = q+9) (odd : q%16 = 15) :
    m.Coprime 2 :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ m)).symm

theorem mUnit (link : 8*m = q+9) (odd : q%16 = 15) (factor : q ∣ 3*p+16) :
    m.Coprime 24 :=
  ((mTwo link odd).pow_right 3).mul_right (mThree link factor)

/-- The first equivalence needs no parity assumption. -/
theorem cofactorIff (hp : 9 ≤ p) (link : 8*m = q+9) (co : 3*p+16 = q*L) :
    m ∣ p-9 ↔ m ∣ 9*L+43 := by
  have cop := mThree link (show q ∣ 3*p+16 from ⟨L,co⟩)
  have e : 3*(p-9)+(9*L+43) = m*(8*L) := by
    have eq := congrArg (· * L) link
    have hp' : p-9+9=p := by omega
    linarith only [eq,co,hp']
  have both : m ∣ 3*(p-9)+(9*L+43) := ⟨_,e⟩
  constructor
  · intro h
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h 3)).mpr both
  · intro h
    exact cop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left h).mpr both)

/-- The equality defining Y, rather than a fixed residue progression, suffices. -/
theorem neighborIff (hp : 9 ≤ p) (link : 8*m = q+9) (odd : q%16 = 15)
    (factor : q ∣ 3*p+16) (near : 27*p+1 = 572*Y) :
    m ∣ p-9 ↔ m ∣ 143*Y-61 := by
  have e : 4*(143*Y-61) = 27*(p-9) := by omega
  constructor
  · intro h
    apply (show m.Coprime 4 from (mTwo link odd).pow_right 2).dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_of_dvd_right h _
  · intro h
    apply (show m.Coprime 27 from (mThree link factor).pow_right 3).dvd_of_dvd_mul_left
    rw [← e]
    exact dvd_mul_of_dvd_right h _

theorem transferIff (hp : 9 ≤ p) (link : 8*m = q+9) (odd : q%16 = 15)
    (factor : q ∣ 3*p+16) (base : 24 ∣ p+q) :
    m ∣ p-9 ↔ 24*m ∣ p+q := by
  have eq : p+q = (p-9)+8*m := by omega
  constructor
  · intro h
    apply (mUnit link odd factor).symm.mul_dvd_of_dvd_of_dvd base
    rw [eq]
    exact dvd_add h (Nat.dvd_mul_left m 8)
  · intro h
    have dv := dvd_trans (Nat.dvd_mul_left m 24) h
    rw [eq] at dv
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left m 8)).mpr dv

/-- Integrality of b follows from a factor of the original shift. -/
theorem dividesSecond (link : 8*m = q+9) (factor : q ∣ 3*p+16) :
    q ∣ p*m+6 := by
  apply (threeUnit factor).dvd_of_dvd_mul_left
  have e : 3*(p*m+6)+2*q = (3*p+16)*m := by linarith only [link]
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left q 2)).mpr
  rw [e]
  exact dvd_mul_of_dvd_left factor _

theorem sizeBound (hp : 9 ≤ p) (link : 8*m = q+9) (co : 3*p+16 = q*L)
    (test : m ∣ p-9) : q^2 ≤ 335*q+72*(3*p+16) := by
  have h := Nat.le_of_dvd (by omega : 0 < 9*L+43) ((cofactorIff hp link co).mp test)
  have bound : q ≤ 72*L+335 := by omega
  have e := Nat.mul_le_mul_left q bound
  linarith only [e,co]


theorem scaleBound (link : 8*m = q+9) (carry : p+q = 24*m*D) : 36*D < p := by
  have hm : 2 ≤ m := by omega
  have hd := Nat.pos_of_mul_pos_left (show 0 < 24*m*D by omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ D by omega)
  rw [hr,hs] at carry
  rw [hr] at link
  rw [hs]
  linarith only [link,carry,Nat.zero_le r,Nat.zero_le s,Nat.zero_le (r*s)]

/-- The equations alone imply strict order. In particular, p is
larger than 36 D, which rules out an extra multiple even for composite p. -/
theorem witness (link : 8*m = q+9) (carry : p+q = 24*m*D) (second : q*b = p*m+6) :
    6*D*m < 6*D*b ∧ 6*D*b < p*D*m*b ∧
    Decomposition p (6*D*m) (6*D*b) (p*D*m*b) ∧
    ¬ p ∣ 6*D*m ∧ ¬ p ∣ 6*D*b := by
  have hm : 2 ≤ m := by omega
  have hq : 0 < q := by omega
  have hd := Nat.pos_of_mul_pos_left (show 0 < 24*m*D by omega)
  have h1 := Nat.mul_le_mul_left (24*m) (show 1 ≤ D by omega)
  have low : 2*q+27 ≤ p := by omega
  have big := scaleBound link carry
  have hp : 0 < p := by omega
  have hb : m < b := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [second]
    have := Nat.mul_le_mul_right m (show q ≤ p by omega)
    omega
  have hm₀ : 0 < m := by omega
  have hb₀ : 0 < b := by omega
  have mp : 6 < p*m := by
    have := Nat.mul_le_mul_left p hm
    omega
  have key : 24*D*m*b = p*(m+b)+6 := by
    rw [show 24*D*m*b = (24*m*D)*b by ring, ← carry,add_mul,second]
    ring
  refine ⟨Nat.mul_lt_mul_of_pos_left hb (by positivity),?_,⟨by positivity,by positivity,
    by positivity,?_⟩,?_,?_⟩
  · rw [show p*D*m*b = p*m*(D*b) by ring, mul_assoc 6 D b]
    exact Nat.mul_lt_mul_of_pos_right mp (by positivity)
  · calc
      _ = 6*p*D^2*m*b*(24*D*m*b) := by ring
      _ = _ := by rw [key]; ring
  · intro h
    have h' := Nat.le_of_dvd (by positivity : 0 < 6*D*m) h
    linarith only [h',carry,low]
  · intro h
    have aux := dvd_mul_of_dvd_left h q
    rw [show 6*D*b*q = 6*D*(q*b) by ring,second,
      show 6*D*(p*m+6) = p*(6*D*m)+36*D by ring] at aux
    have dv := (Nat.dvd_add_iff_right (Nat.dvd_mul_right p _)).mpr aux
    exact big.not_ge (Nat.le_of_dvd (by positivity) dv)

/-- The output retains the prescribed D and b. -/
theorem explicit (link : 8*m = q+9) (factor : q ∣ 3*p+16)
    (hit : 24*m ∣ p+q) :
    let D := (p+q)/(24*m)
    let b := (p*m+6)/q
    6*D*m < 6*D*b ∧ 6*D*b < p*D*m*b ∧
    Decomposition p (6*D*m) (6*D*b) (p*D*m*b) ∧
    ¬ p ∣ 6*D*m ∧ ¬ p ∣ 6*D*b :=
  witness link (Nat.mul_div_cancel' hit).symm (Nat.mul_div_cancel' (dividesSecond link factor))

theorem orderedOfHit (link : 8*m = q+9) (factor : q ∣ 3*p+16)
    (hit : 24*m ∣ p+q) : OrderedTarget p := by
  have hp : 0 < p := by
    have := Nat.le_of_dvd (show 0 < p+q by omega) hit
    omega
  obtain ⟨xy,yz,sol,_,_⟩ := explicit link factor hit
  exact (strictIffOrderedTarget hp).mp ⟨_,_,_,xy,yz,sol⟩

/-- The residue of p modulo 24 suffices for the original choice of q.
No primality assumption is used. -/
theorem orderedOfMinusNine (res : p%24 = 1) (cls : q%48 = 47)
    (factor : q ∣ 3*p+16) (test : (q+9)/8 ∣ p-9) : OrderedTarget p := by
  have h := Nat.le_of_dvd (by omega : 0 < 3*p+16) factor
  have link : 8*((q+9)/8) = q+9 := by omega
  apply orderedOfHit link factor
  exact (transferIff (by omega) link (by omega) factor (by omega)).mp test


/-- The step count for the two shifted parameters is integral. -/
theorem stepCount (cls : q%48 = 47) (link : 8*m = q+9)
    (carry : p+q = 24*m*D) (second : q*b = p*m+6) :
    m%6 = 1 ∧ b%6 = 5 ∧ 6 ∣ m+b ∧ p*((m+b)/6)+1 = 4*D*m*b := by
  have h : 6 ∣ q*(m+b) := by
    rw [show q*(m+b) = (p+q)*m+6 by rw [mul_add,second]; ring,carry]
    exact ⟨4*m*D*m+1,by ring⟩
  have cop : (6 : ℕ).Coprime q := by
    have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ q)
    have c3 := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ q)
    exact c2.mul_left c3
  have dv := cop.dvd_of_dvd_mul_left h
  refine ⟨by omega,by omega,dv,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  calc
    _ = p*(6*((m+b)/6))+6 := by ring
    _ = (p+q)*b := by rw [Nat.mul_div_cancel' dv, add_mul p q b,second]; ring
    _ = _ := by rw [carry]; ring

/-- Both parameters in the second-type test may vary. -/
def FixedSecond (p Q : ℕ) : Prop :=
  ∃ a k : ℕ, 0 < a ∧ 0 < k ∧ Q ∣ p*k+a ∧ 4*a*k ∣ Q+1

private theorem align {c : ℕ} (factor : Q ∣ 3*p+16)
    (hk : 0 < k) (div : Q ∣ p*k+a) (eq : Q+1 = 4*a*k*c) :
    ∃ t : ℕ, 16*k = 3*a+t*Q := by
  obtain ⟨L,co⟩ := factor
  obtain ⟨b,he⟩ := div
  have hc := Nat.pos_of_mul_pos_left (show 0 < 4*a*k*c by omega)
  have h1 := Nat.mul_le_mul_left (4*a*k) (show 1 ≤ c by omega)
  have h2 := Nat.mul_le_mul_left (4*a) (show 1 ≤ k by omega)
  have e : 16*k + 3*b*Q = L*k*Q + 3*a := by
    have h := congrArg (· * k) co
    linarith only [h,he]
  have less : 3*b ≤ L*k := by
    by_contra! gt
    have more := Nat.mul_le_mul_right Q (show L*k+1 ≤ 3*b by omega)
    rw [add_mul,one_mul] at more
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le less
  rw [ht,add_mul] at e
  exact ⟨t,by omega⟩

/-- A positive residual multiple leaves only Q = 23. -/
private theorem exceptional (hq : 1 < Q) (ha : 0 < a) (hk : 0 < k)
    (hn : a ≤ n) (eq : Q+1 = 4*n*k) (ht : 0 < t) (step : 16*k = 3*a+t*Q) :
    Q = 23 := by
  have h : 4*Q+4 = 3*n*a+n*t*Q := by
    have aux := congrArg (n * ·) step
    linarith only [eq,aux]
  have lo := Nat.mul_le_mul_left (4*n) (show 1 ≤ k by omega)
  have le := Nat.mul_le_mul_left (3*n) (show 1 ≤ a by omega)
  have nt := Nat.mul_le_mul_left n (show 1 ≤ t by omega)
  have small : n ≤ 3 := by
    by_contra! gt
    have large := Nat.mul_le_mul_right Q (show 4 ≤ n*t by omega)
    omega
  by_cases h₁ : n = 1
  · have a₁ : a = 1 := by omega
    rw [h₁,a₁,one_mul] at h
    have e : 1+4*Q = t*Q := by omega
    have bad : Q ∣ 1 := (Nat.dvd_add_iff_left (Nat.dvd_mul_left Q 4)).mpr ⟨t,e.trans (mul_comm t Q)⟩
    exact False.elim (hq.not_ge (Nat.le_of_dvd (by decide : 0 < 1) bad))
  have smallT : n*t < 4 := by
    by_contra! gt
    have large := Nat.mul_le_mul_right Q gt
    omega
  have stepOne : t = 1 := by
    by_contra! ne
    have e := Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ t by omega)
    omega
  rcases (by omega : n = 2 ∨ n = 3) with h₂ | h₃
  · rw [h₂,stepOne] at h
    omega
  · rw [h₃,stepOne] at h
    rw [h₃] at eq
    omega


/-- This is the complete test for any input and any factor greater than
one. The factor does not have to be prime. -/
theorem fixedSecondIff (hq : 1 < Q) (factor : Q ∣ 3*p+16) :
    FixedSecond p Q ↔ Q%192 = 191 ∨ Q = 23 := by
  constructor
  · rintro ⟨a,k,ha,hk,div,c,eq⟩
    obtain ⟨t,h⟩ := align factor hk div eq
    by_cases ht : t = 0
    · left
      rw [ht,zero_mul,add_zero] at h
      have e : a = 16*(k/3) := by omega
      have e' : k = 3*(k/3) := by omega
      have dv : 192 ∣ Q+1 := by
        refine ⟨(k/3)*(k/3)*c,?_⟩
        calc
          _ = 4*(16*(k/3))*(3*(k/3))*c := by
            rw [eq,← e,← e']
          _ = _ := by ring
      omega
    · right
      have hc := Nat.pos_of_mul_pos_left (show 0 < 4*a*k*c by omega)
      have an : a ≤ c*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ c by omega)
      exact exceptional hq ha hk an (by rw [eq]; ring) (by omega) h
  · rintro (cls | rfl)
    · exact ⟨16,3,by decide,by decide,by rwa [mul_comm p 3],by omega⟩
    · refine ⟨3,2,by decide,by decide,?_,by decide⟩
      apply (threeUnit factor).dvd_of_dvd_mul_left
      apply (Nat.dvd_add_iff_left (dvd_refl 23)).mpr
      rw [show 3*(p*2+3)+23 = 2*(3*p+16) by ring]
      exact dvd_mul_of_dvd_right factor 2

theorem fixedSecondNoException (hq : 1 < Q) (factor : Q ∣ 3*p+16)
    (avoid : ¬ 23 ∣ 3*p+16) :
    FixedSecond p Q ↔ Q%192 = 191 := by
  rw [fixedSecondIff hq factor]
  exact or_iff_left (by rintro rfl; exact avoid factor)

theorem fixedSecondAtFourteen (hq : 1 < Q) (factor : Q ∣ 3*p+16)
    (cls : p%23 = 14) : FixedSecond p Q ↔ Q%192 = 191 :=
  fixedSecondNoException hq factor (by omega)

/-- For q = 16u - 1 the factor also divides the new linear form. -/
theorem changeRow (form : q+1 = 16*u) (factor : q ∣ 3*p+16) :
    q ∣ p*(3*u)+1 := by
  apply (Nat.dvd_add_iff_left (dvd_refl q)).mpr
  rw [show p*(3*u)+1+q = (3*p+16)*u by linarith only [form]]
  exact dvd_mul_of_dvd_left factor _

theorem changeRowIff (hp : 1 ≤ p) (form : q+1 = 16*u) :
    12*u ∣ q+p ↔ 4*u ∣ p-1 ∧ ((p-1)/(4*u))%3 = 2 := by
  have hu : 0 < 4*u := by omega
  constructor
  · rintro ⟨k,hk⟩
    have high : 4 ≤ 3*k := by
      apply Nat.le_of_mul_le_mul_left _ hu
      rw [show 4*u*(3*k) = 12*u*k by ring,← hk]
      omega
    have e : p-1 = 4*u*(3*k-4) := by
      rw [Nat.mul_sub,show 4*u*(3*k) = 12*u*k by ring,← hk]
      omega
    exact ⟨⟨_,e⟩,by rw [Nat.div_eq_of_eq_mul_right hu e]; omega⟩
  · rintro ⟨⟨k,hk⟩,he⟩
    rw [Nat.div_eq_of_eq_mul_right hu hk] at he
    obtain ⟨j,hj⟩ : 3 ∣ k+4 := by omega
    refine ⟨j,?_⟩
    rw [show 12*u*j = 4*u*(3*j) by ring,← hj,mul_add,← hk]
    omega


/-- All three tests and the scale test with m taken directly from q. -/
theorem criteria (res : p%24 = 1) (cls : q%48 = 47)
    (co : 3*p+16 = q*L) (near : 27*p+1 = 572*Y) :
    let m := (q+9)/8
    (m ∣ p-9 ↔ m ∣ 9*L+43) ∧ (m ∣ p-9 ↔ m ∣ 143*Y-61) ∧
    (m ∣ p-9 ↔ 24*m ∣ p+q) := by
  have factor : q ∣ 3*p+16 := ⟨L,co⟩
  have h := Nat.le_of_dvd (by omega : 0 < 3*p+16) factor
  have link : 8*((q+9)/8) = q+9 := by omega
  exact ⟨cofactorIff (by omega) link co,neighborIff (by omega) link (by omega) factor near,
    transferIff (by omega) link (by omega) factor (by omega)⟩

theorem scaleFormula (link : 8*m = q+9) (carry : p+q = 24*m*D) :
    q+9 ∣ p-9 ∧ D = (1+(p-9)/(q+9))/3 := by
  have hd := Nat.pos_of_mul_pos_left (show 0 < 24*m*D by omega)
  have e : p+q = (q+9)*(3*D) := by rw [carry,← link]; ring
  have eq : p-9 = (q+9)*(3*D-1) := by
    rw [Nat.mul_sub,← e,mul_one]
    omega
  exact ⟨⟨_,eq⟩,by rw [Nat.div_eq_of_eq_mul_right (by omega : 0 < q+9) eq]; omega⟩

/-- The source of the transfer has an ordered solution and a smaller input. -/
theorem smallerSource (link : 8*m = q+9) (carry : p+q = 24*m*D) :
    let n := 20*D-1
    2 < n ∧ n < p ∧ 6*D < 30*D ∧ 30*D < 5*n*D ∧
    Decomposition n (6*D) (30*D) (5*n*D) := by
  have hd := Nat.pos_of_mul_pos_left (show 0 < 24*m*D by omega)
  have low := scaleBound link carry
  let n := 20*D-1
  have hn : 18 < n := by unfold n; omega
  have ne : 1+n = 20*D := by unfold n; omega
  refine ⟨by omega,by omega,by omega,Nat.mul_lt_mul_of_pos_right (by omega : 30 < 5*n) hd,
    ⟨by omega,by omega,Nat.mul_pos (by omega : 0 < 5*n) hd,?_⟩⟩
  change 4*(6*D)*(30*D)*(5*n*D) = n*(6*D*(30*D)+6*D*(5*n*D)+30*D*(5*n*D))
  calc
    _ = 180*n*D^2*(20*D) := by ring
    _ = _ := by rw [← ne]; ring

end ErdosStraus.MinusNine
