import UpstreamTarget
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite window for the smaller multiplier of a Type II solution

The ordinary denominator W need not be the smallest denominator.
Only the two multiples of p are put in increasing order. The two
window tests are proved by products of differences over the integers.
-/

namespace ErdosStraus.HarmonicWindow

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p W q U V D L m j D₀ : ℕ}

/-- Only U and V are ordered. -/
def TypeII (p W U V : ℕ) : Prop :=
  U < V ∧ Decomposition p W (p*U) (p*V)

/-- The factors may occur in either order, and both are positive. -/
def FactorPair (p D : ℕ) : Prop :=
  ∃ U V : ℕ, 0 < U ∧ 0 < V ∧ (4*U-1)*(4*V-1) = 4*D*p+1 ∧ D ∣ U*V

/-- The initial tests need just one divisor in a prescribed class. -/
def Direct (p D : ℕ) : Prop :=
  ∃ Q : ℕ, Q ∣ 4*D*p+1 ∧ Q % (4*D) = 4*D-1

theorem coprimeRow (hp : p.Prime) (unit : ¬ p ∣ W) (row : 4*W = p+q) :
    W.Coprime q := by
  let d := Nat.gcd W q
  have dw : d ∣ W := Nat.gcd_dvd_left W q
  have dq : d ∣ q := Nat.gcd_dvd_right W q
  have dp : d ∣ p := by
    apply (Nat.dvd_add_iff_left dq).mpr
    rw [← row]
    exact dvd_mul_of_dvd_right dw 4
  exact (hp.eq_one_or_self_of_dvd d dp).resolve_right (fun e => unit (e ▸ dw))

theorem decompositionIff (hp : 0 < p) (row : 4*W = p+q)
    (hu : 0 < U) (hv : 0 < V) :
    Decomposition p W (p*U) (p*V) ↔ q*(U*V) = W*(U+V) := by
  have hw : 0 < W := by omega
  have fact : 4*W*(p*U)*(p*V) = p^2*(q*(U*V))+p^3*(U*V) := by rw [row]; ring
  constructor
  · rintro ⟨_,_,_,h⟩
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp 2)
    rw [fact] at h
    linarith only [h]
  · intro h
    refine ⟨hw,Nat.mul_pos hp hu,Nat.mul_pos hp hv,?_⟩
    rw [fact,h]
    ring

theorem factorIdentity (hu : 0 < U) (hv : 0 < V) :
    (4*U-1)*(4*V-1) = 4*D*p+1 ↔ 4*(U*V) = D*p+(U+V) := by
  have h : (4*U-1)*(4*V-1)+4*(U+V) = 16*(U*V)+1 := by
    have e₁ : 4*U-1+1 = 4*U := by omega
    have e₂ : 4*V-1+1 = 4*V := by omega
    have he := congrArg₂ (· * ·) e₁ e₂
    linarith only [he,e₁,e₂]
  constructor <;> intro he <;> linarith only [h,he]

/-- Clearing denominators and using coprimality gives the common
integer D in the sum, the product and the shifted factorization. -/
theorem commonIndex (hp : 0 < p) (row : 4*W = p+q) (cop : W.Coprime q)
    (sol : Decomposition p W (p*U) (p*V)) :
    ∃ D : ℕ, 0 < D ∧ U+V = D*q ∧ U*V = D*W ∧
      (4*U-1)*(4*V-1) = 4*D*p+1 := by
  have hu := Nat.pos_of_mul_pos_left sol.2.1
  have hv := Nat.pos_of_mul_pos_left sol.2.2.1
  have h := (decompositionIff hp row hu hv).mp sol
  have dv : W ∣ U*V := cop.dvd_of_dvd_mul_left ⟨_,h⟩
  obtain ⟨D,hd⟩ := dv
  have dp := Nat.pos_of_mul_pos_left (show 0 < W*D by rw [← hd]; exact Nat.mul_pos hu hv)
  have he : U+V = D*q := by
    apply Nat.eq_of_mul_eq_mul_left sol.1
    rw [← h,hd]
    ring
  rw [mul_comm W D] at hd
  refine ⟨D,dp,he,hd,(factorIdentity hu hv).mpr ?_⟩
  rw [hd,he,show 4*(D*W) = D*(4*W) by ring,row]
  ring

/-- The divisibility condition on the factors is sufficient to recover
both positive coordinates W and q. -/
theorem fromFactorPair (hp : 0 < p) (pair : FactorPair p D) :
    ∃ W q U V : ℕ, 0 < q ∧ 4*W = p+q ∧ U+V = D*q ∧ U*V = D*W ∧
      Decomposition p W (p*U) (p*V) := by
  obtain ⟨U,V,hu,hv,fact,W,hw⟩ := pair
  have eq := (factorIdentity hu hv).mp fact
  rw [hw,show 4*(D*W) = D*(4*W) by ring] at eq
  have gt : p < 4*W := Nat.lt_of_mul_lt_mul_left (a := D) (by omega)
  let q := 4*W-p
  have row : 4*W = p+q := by unfold q; omega
  have he : U+V = D*q := by rw [row,mul_add] at eq; omega
  refine ⟨W,q,U,V,by omega,row,he,hw,(decompositionIff hp row hu hv).mpr ?_⟩
  rw [he,hw]
  ring

theorem orderedOfPair (hp : p.Prime) (res : p%4 = 1)
    (pair : FactorPair p D) : OrderedTarget p := by
  obtain ⟨_,_,_,_,_,_,_,_,sol⟩ := fromFactorPair hp.pos pair
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res hp.eq_one_or_self_of_dvd sol)


/-- For index one the complementary factor is also 3 modulo 4. -/
theorem indexOneIff : FactorPair p 1 ↔ Direct p 1 := by
  constructor
  · rintro ⟨U,V,hu,_,he,_⟩
    exact ⟨4*U-1,⟨4*V-1,he.symm⟩,by omega⟩
  · rintro ⟨Q,⟨R,he⟩,hq⟩
    have hr : R%4 = 3 := by
      have e := congrArg (fun x : ℕ => x%4) he
      change (4*1*p+1)%4 = (Q*R)%4 at e
      rw [Nat.mul_mod Q R, show Q%4 = 3 by omega] at e
      omega
    let U := (Q+1)/4
    let V := (R+1)/4
    refine ⟨U,V,by omega,by omega,?_,one_dvd _⟩
    rw [show 4*U-1 = Q by omega,show 4*V-1 = R by omega,← he]

/-- At index two the sum and the product force both factors to be
7 modulo 8. Conversely their divisors yield two even multipliers. -/
theorem indexTwoIff : FactorPair p 2 ↔ Direct p 2 := by
  constructor
  · rintro ⟨U,V,hu,hv,he,dv⟩
    have e := (factorIdentity hu hv).mp he
    have even := Nat.prime_two.dvd_mul.mp dv
    exact ⟨4*U-1,⟨4*V-1,he.symm⟩,by omega⟩
  · rintro ⟨Q,⟨R,he⟩,hq⟩
    have hr : R%8 = 7 := by
      have e := congrArg (fun x : ℕ => x%8) he
      change (4*2*p+1)%8 = (Q*R)%8 at e
      rw [Nat.mul_mod Q R,show Q%8 = 7 by omega] at e
      omega
    let U := (Q+1)/4
    let V := (R+1)/4
    refine ⟨U,V,by omega,by omega,?_,dvd_mul_of_dvd_left (by omega : 2 ∣ U) _⟩
    rw [show 4*U-1 = Q by omega,show 4*V-1 = R by omega,← he]

theorem orderedOfDirect (hp : p.Prime) (res : p%4 = 1)
    (hit : Direct p 1 ∨ Direct p 2) : OrderedTarget p := by
  rcases hit with a | b
  · exact orderedOfPair hp res (indexOneIff.mpr a)
  · exact orderedOfPair hp res (indexTwoIff.mpr b)

/-- The exact range of the smaller multiplier. -/
theorem harmonicRange (hw : 0 < W) (hu : 0 < U) (lt : U < V)
    (eq : q*(U*V) = W*(U+V)) : W < q*U ∧ q*U < 2*W := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := V)
    have pos := Nat.mul_pos hw hu
    linarith only [eq,pos]
  · apply Nat.lt_of_mul_lt_mul_right (a := V)
    have less := Nat.mul_lt_mul_of_pos_left lt hw
    linarith only [eq,less]

/-- The error divides U squared with quotient exactly D. -/
theorem squareQuotient (sum : U+V = D*q) (prod : U*V = D*W)
    (gap : q*U = W+m) : U^2 = D*m := by
  calc
    _ = U*(U+V)-U*V := by rw [mul_add,Nat.add_sub_cancel]; ring
    _ = D*(q*U)-D*W := by rw [sum,prod]; congr 1; ring
    _ = _ := by rw [gap,mul_add,Nat.add_sub_cancel_left]

/-- The square test constructs the actual larger denominator without any
additional size bound. This lemma does not order the two multiples. -/
theorem recover (hp : 0 < p) (row : 4*W = p+q)
    (gap : q*U = W+m) (hm : 0 < m) (test : m ∣ U^2) :
    m*(W*U/m) = W*U ∧ Decomposition p W (p*U) (p*(W*U/m)) := by
  have hw : 0 < W := by omega
  have hu := Nat.pos_of_mul_pos_left (show 0 < q*U by omega)
  have dv : m ∣ W*U := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right m U)).mpr
    rw [← add_mul, ← gap,show q*U*U=q*U^2 by ring]
    exact dvd_mul_of_dvd_right test _
  have e := Nat.mul_div_cancel' dv
  have hv := Nat.pos_of_mul_pos_left
    (show 0 < m*(W*U/m) by rw [e]; exact Nat.mul_pos hw hu)
  refine ⟨e,(decompositionIff hp row hu hv).mpr ?_⟩
  rw [← mul_assoc,gap,add_mul,e]
  ring


/-- The complementary multiplier is uniquely determined at each U. -/
theorem multiplierFormula (hp : 0 < p) (row : 4*W = p+q)
    (gap : q*U = W+m) (hm : 0 < m)
    (sol : Decomposition p W (p*U) (p*V)) : V = W*U/m := by
  have hu := Nat.pos_of_mul_pos_left sol.2.1
  have hv := Nat.pos_of_mul_pos_left sol.2.2.1
  have eq := (decompositionIff hp row hu hv).mp sol
  rw [← mul_assoc,gap,add_mul] at eq
  exact (Nat.div_eq_of_eq_mul_right hm (by linarith only [eq] : W*U=m*V)).symm

/-- An exact two-sided test at a prescribed smaller multiplier. -/
theorem candidateIff (hp : 0 < p) (row : 4*W = p+q) (cop : W.Coprime q) :
    (∃ V, TypeII p W U V) ↔ W < q*U ∧ q*U < 2*W ∧ q*U-W ∣ U^2 := by
  constructor
  · rintro ⟨V,lt,sol⟩
    have hu := Nat.pos_of_mul_pos_left sol.2.1
    have hv := Nat.pos_of_mul_pos_left sol.2.2.1
    obtain ⟨lo,hi⟩ := harmonicRange sol.1 hu lt ((decompositionIff hp row hu hv).mp sol)
    obtain ⟨D,_,sum,prod,_⟩ := commonIndex hp row cop sol
    have e := squareQuotient sum prod (show q*U=W+(q*U-W) by omega)
    exact ⟨lo,hi,⟨D,e.trans (mul_comm _ _)⟩⟩
  · rintro ⟨lo,hi,test⟩
    obtain ⟨eq,sol⟩ := recover hp row (show q*U = W+(q*U-W) by omega) (by omega) test
    refine ⟨W*U/(q*U-W),?_,sol⟩
    apply Nat.lt_of_mul_lt_mul_left (a := q*U-W)
    rw [eq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_mul_pos_left sol.2.1)

private theorem productWeak {x y t : ℕ} (left : t ≤ x) (right : t ≤ y) :
    t*(x+y) ≤ x*y+t^2 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le left
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le right
  linarith only [Nat.zero_le (u*v)]

private theorem productStrict {x y t : ℕ} (left : t < x) (right : t < y) :
    t*(x+y) < x*y+t^2 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ x by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ y by omega)
  linarith only [Nat.zero_le u,Nat.zero_le v,Nat.zero_le (u*v)]

/-- Beyond the window the ordinary product gives a weak inequality.
The product at the rational threshold is strictly positive. -/
theorem outsideBounds (row : 4*W = p+q) (gap : q*L = W+m) (hm : 0 < m)
    (sum : U+V = D*q) (prod : U*V = D*W) (uv : U ≤ V) (far : L+j ≤ U) :
    D*(j*q+m) ≤ (L+j)^2 ∧ 16*D*j*q^3 < (p+(4*j+1)*q)^2 := by
  have e : q*(L+j) = W+m+j*q := by rw [mul_add,gap]; ring
  constructor
  · have h := productWeak far (far.trans uv)
    rw [sum,prod,show (L+j)*(D*q) = D*(q*(L+j)) by ring,e] at h
    linarith only [h]
  · have gt : W+j*q < q*U := by
      have step := Nat.mul_le_mul_left q far
      omega
    have h := productStrict gt (gt.trans_le (Nat.mul_le_mul_left q uv))
    rw [show q*U*(q*V) = q^2*(U*V) by ring,← mul_add,sum,prod] at h
    rw [show p+(4*j+1)*q = 4*(W+j*q) by rw [mul_add 4 W, row]; ring]
    linarith only [h]

/-- Exclusion can be proved by any method and need only concern positive D. -/
def Excluded (p D₀ : ℕ) : Prop := ∀ D, 0 < D → D < D₀ → ¬ FactorPair p D

def Threshold (p q L m j D₀ : ℕ) : Prop :=
  D₀*(j*q+m) > (L+j)^2 ∨ 16*D₀*j*q^3 ≥ (p+(4*j+1)*q)^2

private theorem ceilLower (gap : q*L = W+m) (lt : m < q) (lo : W < q*U) : L ≤ U := by
  by_contra! h
  have he := Nat.mul_le_mul_left q (show U+1 ≤ L by omega)
  rw [mul_add,mul_one] at he
  omega

theorem window (hp : 0 < p) (row : 4*W = p+q) (cop : W.Coprime q)
    (gap : q*L = W+m) (hm : 0 < m) (lt : m < q)
    (exc : Excluded p D₀) (test : Threshold p q L m j D₀)
    (sol : TypeII p W U V) : L ≤ U ∧ U < L+j := by
  obtain ⟨D,dp,sum,prod,fact⟩ := commonIndex hp row cop sol.2
  have hu := Nat.pos_of_mul_pos_left sol.2.2.1
  have hv := Nat.pos_of_mul_pos_left sol.2.2.2.1
  have low : D₀ ≤ D := by
    by_contra! hd
    exact exc D dp hd ⟨U,V,hu,hv,fact,⟨W,prod⟩⟩
  have lo := ((candidateIff hp row cop).mp ⟨V,sol⟩).1
  refine ⟨ceilLower gap lt lo,?_⟩
  by_contra! far
  obtain ⟨h₁,h₂⟩ := outsideBounds row gap hm sum prod sol.1.le far
  rcases test with x | y
  · exact x.not_ge ((Nat.mul_le_mul_right _ low).trans h₁)
  · exact h₂.not_ge (y.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 16 low))))


/-- Under either threshold, each passing candidate gives a solution
and every solution supplies a passing candidate in the indicated range. -/
theorem windowIff (hp : 0 < p) (row : 4*W = p+q) (cop : W.Coprime q)
    (gap : q*L = W+m) (hm : 0 < m) (lt : m < q)
    (exc : Excluded p D₀) (test : Threshold p q L m j D₀) :
    (∃ U V, TypeII p W U V) ↔ ∃ U, L ≤ U ∧ U < L+j ∧ q*U < 2*W ∧ q*U-W ∣ U^2 := by
  constructor
  · rintro ⟨U,V,sol⟩
    obtain ⟨lo,hi⟩ := window hp row cop gap hm lt exc test sol
    exact ⟨U,lo,hi,((candidateIff hp row cop).mp ⟨V,sol⟩).2⟩
  · rintro ⟨U,lo,_,hi,dv⟩
    have h := Nat.mul_le_mul_left q lo
    exact ⟨U,(candidateIff hp row cop).mpr ⟨by omega,hi,dv⟩⟩

theorem excludeSmall (one : ¬ Direct p 1) (two : ¬ Direct p 2) : Excluded p 3 := by
  intro D hd lt pair
  rcases (by omega : D = 1 ∨ D = 2) with rfl | rfl
  · exact one (indexOneIff.mp pair)
  · exact two (indexTwoIff.mp pair)

theorem excludeNone (p : ℕ) : Excluded p 1 := by
  intro D _ lt
  omega

/-- The first candidate always works when its error divides L squared.
No window threshold or small-factor exclusion is needed here. -/
theorem firstSolution (hp : p.Prime) (res : p%4 = 1) (row : 4*W = p+q)
    (gap : q*L = W+m) (hm : 0 < m) (lt : m < q) (dv : m ∣ L^2) :
    TypeII p W L (W*L/m) := by
  let V := W*L/m
  obtain ⟨_,sol⟩ := recover hp.pos row gap hm dv
  have hl := Nat.pos_of_mul_pos_left sol.2.1
  have hv := Nat.pos_of_mul_pos_left sol.2.2.1
  have eq := (decompositionIff hp.pos row hl hv).mp sol
  have lo : W < q*V := by
    apply Nat.lt_of_mul_lt_mul_right (a := L)
    have pos := Nat.mul_pos sol.1 hv
    unfold V
    linarith only [eq,pos]
  have ne := (ErdosStraus.Order.pairwiseDistinct res hp.eq_one_or_self_of_dvd sol).2.2
  have strict : L ≠ V := fun h => ne (congrArg (p*·) h)
  exact ⟨lt_of_le_of_ne (ceilLower gap lt lo) strict,sol⟩

/-- Classification including uniqueness of the two ordered multipliers. -/
theorem firstClassification (hp : p.Prime) (res : p%4 = 1) (row : 4*W = p+q)
    (cop : W.Coprime q) (gap : q*L = W+m) (hm : 0 < m) (lt : m < q)
    (exc : Excluded p D₀) (test : Threshold p q L m 1 D₀) :
    TypeII p W U V ↔ m ∣ L^2 ∧ U = L ∧ V = W*L/m := by
  constructor
  · intro sol
    obtain ⟨lo,hi⟩ := window hp.pos row cop gap hm lt exc test sol
    have h : U = L := by omega
    subst U
    have dv := ((candidateIff hp.pos row cop).mp ⟨V,sol⟩).2.2
    rw [gap,Nat.add_sub_cancel_left] at dv
    exact ⟨dv,rfl,multiplierFormula hp.pos row gap hm sol.2⟩
  · rintro ⟨dv,rfl,rfl⟩
    exact firstSolution hp res row gap hm lt dv

theorem firstIff (hp : p.Prime) (res : p%4 = 1) (row : 4*W = p+q)
    (cop : W.Coprime q) (gap : q*L = W+m) (hm : 0 < m) (lt : m < q)
    (exc : Excluded p D₀) (test : Threshold p q L m 1 D₀) :
    (∃ U V, TypeII p W U V) ↔ m ∣ L^2 := by
  constructor
  · rintro ⟨U,V,sol⟩
    exact ((firstClassification hp res row cop gap hm lt exc test).mp sol).1
  · intro dv
    exact ⟨_,_,firstSolution hp res row gap hm lt dv⟩

/-- The two initial exclusions permit the constants 3 and 48.
The equality case in the second test is included. -/
theorem improvedFirstIff (hp : p.Prime) (res : p%4 = 1) (unit : ¬ p ∣ W)
    (row : 4*W = p+q) (gap : q*L = W+m) (hm : 0 < m) (lt : m < q)
    (one : ¬ Direct p 1) (two : ¬ Direct p 2)
    (test : 3*(q+m) > (L+1)^2 ∨ 48*q^3 ≥ (p+5*q)^2) :
    (∃ U V, TypeII p W U V) ↔ m ∣ L^2 := by
  apply firstIff hp res row (coprimeRow hp unit row) gap hm lt (excludeSmall one two)
  simpa [Threshold] using test

/-- With no exclusion, the corresponding constants are 1 and 16. -/
theorem basicFirstIff (hp : p.Prime) (res : p%4 = 1) (unit : ¬ p ∣ W)
    (row : 4*W = p+q) (gap : q*L = W+m) (hm : 0 < m) (lt : m < q)
    (test : q+m > (L+1)^2 ∨ 16*q^3 ≥ (p+5*q)^2) :
    (∃ U V, TypeII p W U V) ↔ m ∣ L^2 := by
  apply firstIff hp res row (coprimeRow hp unit row) gap hm lt (excludeNone p)
  simpa [Threshold] using test

theorem orderedOfFirst (hp : p.Prime) (res : p%4 = 1) (row : 4*W = p+q)
    (gap : q*L = W+m) (hm : 0 < m) (lt : m < q) (dv : m ∣ L^2) : OrderedTarget p := by
  have sol := firstSolution hp res row gap hm lt dv
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res hp.eq_one_or_self_of_dvd sol.2)


/-- The ceiling and its positive error follow from the original row
assumptions, including the modular condition on p. -/
theorem ceilingData (hp : p.Prime) (res : p%4 = 1) (unit : ¬ p ∣ W)
    (row : 4*W = p+q) :
    q*(W/q+1) = W+(q-W%q) ∧ 0 < q-W%q ∧ q-W%q < q := by
  have hq : 1 < q := by omega
  have cop := coprimeRow hp unit row
  have nonzero : W%q ≠ 0 := by
    intro he
    have bad := Nat.eq_one_of_dvd_coprimes cop (Nat.dvd_of_mod_eq_zero he) (dvd_refl q)
    omega
  have hi := Nat.mod_lt W (show 0 < q by omega)
  have e := Nat.mod_add_div W q
  rw [mul_add,mul_one]
  omega

/-- The ordinary denominator cannot itself be a multiple of p. -/
theorem ordinaryUnit (hp : 0 < p) (row : 4*W = p+q)
    (sol : Decomposition p W (p*U) (p*V)) : ¬ p ∣ W := by
  have hu := Nat.pos_of_mul_pos_left sol.2.1
  have hv := Nat.pos_of_mul_pos_left sol.2.2.1
  have eq := (decompositionIff hp row hu hv).mp sol
  rintro ⟨k,rfl⟩
  have hk := Nat.pos_of_mul_pos_left sol.1
  have big : 4*(k*(U*V)) = U*V+k*(U+V) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      _ = 4*(p*k)*(U*V) := by ring
      _ = _ := by rw [row,add_mul,eq]; ring
  have h₁ := Nat.mul_le_mul_right (U*V) (show 1 ≤ k by omega)
  have h₂ := Nat.mul_le_mul_left (k*U) (show 1 ≤ V by omega)
  have h₃ := Nat.mul_le_mul_left (k*V) (show 1 ≤ U by omega)
  have pos := Nat.mul_pos hk (Nat.mul_pos hu hv)
  linarith only [h₁,h₂,h₃,big,pos]

/-- A factor pair of fixed index is equivalent to an ordered Type II
solution at that index. The ordinary denominator is recovered, not fixed. -/
theorem factorPairIff (hp : p.Prime) (res : p%4 = 1) :
    FactorPair p D ↔ ∃ W q U V : ℕ, 0 < q ∧ 4*W = p+q ∧ ¬ p ∣ W ∧
      U+V = D*q ∧ U*V = D*W ∧ TypeII p W U V := by
  constructor
  · intro pair
    obtain ⟨W,q,U,V,hq,row,sum,prod,sol⟩ := fromFactorPair hp.pos pair
    have unit := ordinaryUnit hp.pos row sol
    have ne := (ErdosStraus.Order.pairwiseDistinct res hp.eq_one_or_self_of_dvd sol).2.2
    have uv : U ≠ V := fun h => ne (congrArg (p*·) h)
    rcases lt_or_gt_of_ne uv with lt | lt
    · exact ⟨W,q,U,V,hq,row,unit,sum,prod,lt,sol⟩
    · have hu := Nat.pos_of_mul_pos_left sol.2.1
      have hv := Nat.pos_of_mul_pos_left sol.2.2.1
      have eq := (decompositionIff hp.pos row hu hv).mp sol
      refine ⟨W,q,V,U,hq,row,unit,(add_comm _ _).trans sum,(mul_comm _ _).trans prod,
        lt,(decompositionIff hp.pos row hv hu).mpr ?_⟩
      rw [mul_comm V U,add_comm V U,eq]
  · rintro ⟨W,q,U,V,_,row,_,sum,prod,_,sol⟩
    have hu := Nat.pos_of_mul_pos_left sol.2.1
    have hv := Nat.pos_of_mul_pos_left sol.2.2.1
    refine ⟨U,V,hu,hv,(factorIdentity hu hv).mpr ?_,⟨W,prod⟩⟩
    rw [prod,sum,show 4*(D*W) = D*(4*W) by ring,row]
    ring

end ErdosStraus.HarmonicWindow
