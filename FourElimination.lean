import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite elimination in the four-unit-fraction bound

The arithmetic part of the line argument, the three-point relation
and the final bilinear count. These bounds hold for every finite
set of admissible parameters. No asymptotic hypotheses are used.
-/

namespace ErdosStraus.FourElimination

open Finset

/-- Twice the number of positive divisors. This counts a sign, or
the two branches of an integer-valued quadratic. -/
def cap (d : ℤ) : ℕ := 2*d.natAbs.divisors.card

private theorem twoBranches {α : Type*} (s : Finset α) (f tag : α → ℤ) {d : ℤ}
    (hd : d ≠ 0) (div : ∀ x ∈ s, f x ∣ d)
    (inj : ∀ x ∈ s, ∀ y ∈ s, (f x).natAbs = (f y).natAbs →
      (0 ≤ tag x ↔ 0 ≤ tag y) → x = y) :
    s.card ≤ cap d := by
  have hc : ((univ : Finset Bool) ×ˢ d.natAbs.divisors).card = cap d := by
    simp [cap]
  rw [← hc]
  apply card_le_card_of_injOn (fun x => (decide (0 ≤ tag x),(f x).natAbs))
  · intro x hx
    obtain ⟨k,hk⟩ := div x hx
    exact mem_product.mpr ⟨mem_univ _, Nat.mem_divisors.mpr
      ⟨⟨k.natAbs,by rw [hk,Int.natAbs_mul]⟩, by omega⟩⟩
  · intro x hx y hy e
    simp only [Prod.mk.injEq,decide_eq_decide] at e
    exact inj x hx y hy e.2 e.1

/-- A nonconstant affine divisor of a fixed nonzero integer. -/
theorem affine (s : Finset ℤ) {a b d : ℤ} (ha : a ≠ 0) (hd : d ≠ 0)
    (div : ∀ i ∈ s, a*i+b ∣ d) : s.card ≤ cap d := by
  refine twoBranches s (fun i => a*i+b) (fun i => a*i+b) hd div ?_
  intro x _ y _ eq side
  exact mul_left_cancel₀ ha (show a*x = a*y by omega)

/-- A positive quadratic divisor. Equal values on the same side of
the vertex give equal integer parameters. -/
theorem quadratic (s : Finset ℤ) {a b c d : ℤ} (ha : a ≠ 0) (hd : d ≠ 0)
    (pos : ∀ i ∈ s, 0 < a*i^2+b*i+c)
    (div : ∀ i ∈ s, a*i^2+b*i+c ∣ d) : s.card ≤ cap d := by
  refine twoBranches s (fun i => a*i^2+b*i+c) (fun i => 2*a*i+b) hd div ?_
  intro x hx y hy eq side
  have px := pos x hx
  have py := pos y hy
  have e : a*x^2+b*x+c = a*y^2+b*y+c := by omega
  have q : (x-y)*(a*(x+y)+b) = 0 := by linear_combination e
  rcases mul_eq_zero.mp q with h | h
  · exact sub_eq_zero.mp h
  have h' : 2*a*x+b + (2*a*y+b) = 0 := by linear_combination 2*h
  exact mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
    (show 2*a*x = 2*a*y by omega)

/-- Every nondegenerate bilinear equation embeds into the signed
divisors of its determinant. No sign restriction on x,y is needed. -/
theorem bilinear (s : Finset (ℤ × ℤ)) {a b c d : ℤ}
    (ha : a ≠ 0) (hd : b*c-a*d ≠ 0)
    (eq : ∀ p ∈ s, a*p.1*p.2+b*p.2+c*p.1+d = 0) :
    s.card ≤ cap (b*c-a*d) := by
  have prod : ∀ p ∈ s, (a*p.1+b)*(a*p.2+c) = b*c-a*d := by
    intro p hp
    linear_combination a*(eq p hp)
  refine twoBranches s (fun p => a*p.1+b) (fun p => a*p.1+b) hd
    (fun p hp => ⟨_,(prod p hp).symm⟩) ?_
  intro x hx y hy e side
  have h : a*x.1+b = a*y.1+b := by omega
  have nz : a*y.1+b ≠ 0 := by
    intro zero
    apply hd
    rw [← prod y hy,zero,zero_mul]
  have eq' := (prod x hx).trans (prod y hy).symm
  rw [h] at eq'
  have hy' := mul_left_cancel₀ nz eq'
  exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel h))
    (mul_left_cancel₀ ha (add_right_cancel hy'))

/-! ## Affine over quadratic on a line -/

def remainder (u₁ u₀ v₂ v₁ v₀ : ℤ) := v₂*u₀^2-v₁*u₁*u₀+v₀*u₁^2

theorem elimination (u₁ u₀ v₂ v₁ v₀ i : ℤ) :
    u₁^2*(v₂*i^2+v₁*i+v₀) =
      (u₁*i+u₀)*(v₂*u₁*i+(v₁*u₁-v₂*u₀)) + remainder u₁ u₀ v₂ v₁ v₀ := by
  unfold remainder
  ring

/-- A nonzero remainder bounds the number of quadratic values.
When the remainder vanishes, cancel the nonzero quadratic value
against the given integer quotient. -/
theorem line (s : Finset ℤ) {u₁ u₀ v₂ v₁ v₀ : ℤ} (hu : u₁ ≠ 0) (hv : v₂ ≠ 0)
    (pos : ∀ i ∈ s, 0 < v₂*i^2+v₁*i+v₀)
    (div : ∀ i ∈ s, v₂*i^2+v₁*i+v₀ ∣ u₁*i+u₀) :
    s.card ≤ cap (if remainder u₁ u₀ v₂ v₁ v₀ = 0 then u₁^2
      else remainder u₁ u₀ v₂ v₁ v₀) := by
  split
  next zero =>
    apply affine s (a := v₂*u₁) (b := v₁*u₁-v₂*u₀) (mul_ne_zero hv hu) (pow_ne_zero _ hu)
    intro i hi
    obtain ⟨b,hb⟩ := div i hi
    have e := elimination u₁ u₀ v₂ v₁ v₀ i
    rw [zero,add_zero,hb] at e
    refine ⟨b, mul_right_cancel₀ (pos i hi).ne' ?_⟩
    linear_combination e
  next nonzero =>
    apply quadratic s hv nonzero pos
    intro i hi
    have e := elimination u₁ u₀ v₂ v₁ v₀ i
    rw [← sub_eq_of_eq_add' e]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left (div i hi) _)


/-- Actual lines, including a horizontal tangent and a zero resultant.
The positive denominator suffices for cancellation. -/
theorem tangent (s : Finset ℤ) {M B f q P D A a c : ℤ}
    (hM : 0 < M) (hB : 0 < B) (hf : 0 < f) (hq : 0 < q) (hD : 0 < D) (ha : 0 < a)
    (pos : ∀ i ∈ s, 0 < M*f*(a+P*i)*(c+q*i)-A)
    (div : ∀ i ∈ s, M*f*(a+P*i)*(c+q*i)-A ∣ B*(a+P*i)+D*f) :
    let R := remainder (B*P) (B*a+D*f) (M*f*P*q) (M*f*(a*q+P*c)) (M*f*a*c-A)
    ∃ d : ℤ, d ≠ 0 ∧ (d = B*a+D*f ∨ d = R ∨ d = (B*P)^2) ∧ s.card ≤ cap d := by
  dsimp only
  by_cases hp : P = 0
  · subst P
    refine ⟨B*a+D*f,by positivity,Or.inl rfl,?_⟩
    apply affine s (a := M*f*a*q) (b := M*f*a*c-A) (by positivity) (by positivity)
    intro i hi
    rw [show M*f*a*q*i+(M*f*a*c-A) = M*f*(a+0*i)*(c+q*i)-A by ring]
    simpa using div i hi
  let R := remainder (B*P) (B*a+D*f) (M*f*P*q) (M*f*(a*q+P*c)) (M*f*a*c-A)
  refine ⟨if R = 0 then (B*P)^2 else R,?_,?_,?_⟩
  · split <;> first | assumption | positivity
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have quad (i : ℤ) : M*f*P*q*i^2+M*f*(a*q+P*c)*i+(M*f*a*c-A) =
      M*f*(a+P*i)*(c+q*i)-A := by ring
  refine line s (by positivity) (by positivity) ?_ ?_
  · intro i hi
    rw [quad]
    exact pos i hi
  · intro i hi
    rw [quad,show B*P*i+(B*a+D*f) = B*(a+P*i)+D*f by ring]
    exact div i hi

/-! ## Three consecutive points on an inverse line -/

/-- Eliminate the slope and intercept modulo l, with arbitrary
integer gaps u and v. -/
theorem tripleRelation {l x b y A B j u v : ℤ}
    (left : x*(A*j+B) ≡ 1 [ZMOD l])
    (mid : b*(A*(j+u)+B) ≡ 1 [ZMOD l])
    (right : y*(A*(j+u+v)+B) ≡ 1 [ZMOD l]) :
    ∃ L : ℤ, v*b*y+u*x*b-(u+v)*x*y = L*l := by
  have h := ((left.mul_left (v*b*y)).add (right.mul_left (u*x*b))).sub
    (mid.mul_left ((u+v)*x*y))
  rw [show v*b*y*(x*(A*j+B))+u*x*b*(y*(A*(j+u+v)+B))-
    (u+v)*x*y*(b*(A*(j+u)+B)) = 0 by ring] at h
  simp only [mul_one] at h
  obtain ⟨L,hL⟩ := Int.modEq_zero_iff_dvd.mp h.symm
  exact ⟨L, by rw [hL,mul_comm l L]⟩

/-- The middle inverse and the short nonzero gap product exclude the
singular bilinear equation, even at composite moduli. -/
theorem tripleNonzero {l b u v w : ℤ} (L : ℤ) (unit : b*w ≡ 1 [ZMOD l])
    (short : 0 < u*v ∧ u*v < l) : u*v*b^2-(u+v)*L*l ≠ 0 := by
  intro zero
  have d : l ∣ u*v*b^2 := ⟨(u+v)*L, by rw [mul_comm l]; exact sub_eq_zero.mp zero⟩
  have e := (unit.pow 2).mul_left (u*v)
  rw [mul_pow,← mul_assoc,one_pow,mul_one] at e
  have f := e.dvd_iff.mp (dvd_mul_of_dvd_left d _)
  exact (not_le.mpr short.2) (Int.le_of_dvd short.1 f)

/-- The outer pair is counted by the determinant, at fixed middle
point and fixed integral lift. -/
theorem tripleCount (s : Finset (ℤ × ℤ)) {l b u v w L : ℤ}
    (unit : b*w ≡ 1 [ZMOD l]) (hu : 0 < u) (hv : 0 < v) (short : u*v < l)
    (eq : ∀ p ∈ s, v*b*p.2+u*p.1*b-(u+v)*p.1*p.2 = L*l) :
    s.card ≤ cap (u*v*b^2-(u+v)*L*l) := by
  have e : (-v*b)*(-u*b)-(u+v)*(L*l) = u*v*b^2-(u+v)*L*l := by ring
  rw [← e]
  apply bilinear s (by positivity) (by rw [e]; exact tripleNonzero L unit ⟨by positivity,short⟩)
  intro p hp
  linear_combination -(eq p hp)

/-! ## The final bilinear lift -/

/-- Before normalization the determinant is a known nonzero product. -/
theorem rawDeterminant (m k d n H e : ℤ) :
    (-d*n*k)*(m*k*H)-m*k^2*(-d*n*H-e) = m*k^2*e := by ring

/-- A small common factor with the modulus rules out the vertical
and horizontal lines that could otherwise occur in a singular lift. -/
theorem finalNonzero {l h r C D E U V W : ℤ} (L : ℤ) (hl : 0 < l) (hr : r ≠ 0)
    (u : U ≡ r*C [ZMOD l]) (v : V ≡ r*D [ZMOD l]) (w : W ≡ r*E [ZMOD l])
    (small : r^2*(Int.gcd (C*D-h*E) l : ℤ) < l) :
    U*V-r*h*(W-L*l) ≠ 0 := by
  let a := C*D-h*E
  have modW : W-L*l ≡ r*E [ZMOD l] := by
    exact (show W-L*l ≡ W [ZMOD l] from Int.modEq_iff_dvd.mpr ⟨L, by ring⟩).trans w
  have eq := (u.mul v).sub (modW.mul_left (r*h))
  rw [show r*C*(r*D)-r*h*(r*E) = r^2*a by unfold a; ring] at eq
  intro zero
  rw [zero] at eq
  have div := Int.modEq_zero_iff_dvd.mp eq.symm
  have d : l ∣ r^2*(Int.gcd a l : ℤ) := by
    rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left div _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have gp := Int.gcd_pos_of_ne_zero_right a hl.ne'
  exact (not_le.mpr small) (Int.le_of_dvd (by positivity) d)

/-- A finite bound on the pairs of coordinates in one lifted line. -/
theorem finalCount (s : Finset (ℤ × ℤ)) {l h r C D E U V W L : ℤ}
    (hl : 0 < l) (hr : r ≠ 0) (hh : h ≠ 0)
    (u : U ≡ r*C [ZMOD l]) (v : V ≡ r*D [ZMOD l]) (w : W ≡ r*E [ZMOD l])
    (small : r^2*(Int.gcd (C*D-h*E) l : ℤ) < l)
    (eq : ∀ p ∈ s, r*h*p.1*p.2+U*p.2+V*p.1+W = L*l) :
    s.card ≤ cap (U*V-r*h*W+r*h*L*l) := by
  rw [show U*V-r*h*W+r*h*L*l = U*V-r*h*(W-L*l) by ring]
  apply bilinear s (mul_ne_zero hr hh) (finalNonzero L hl hr u v w small)
  intro p hp
  linear_combination eq p hp


/-- Multiplication by a unit preserves the exact gcd of the
determinant with the working modulus. -/
theorem normalizedGcd {l s t A B C D h U V W : ℤ}
    (unit : s*t ≡ 1 [ZMOD l])
    (a : h ≡ s*A [ZMOD l]) (b : U ≡ s*B [ZMOD l])
    (c : V ≡ s*C [ZMOD l]) (d : W ≡ s*D [ZMOD l]) :
    Int.gcd (U*V-h*W) l = Int.gcd (B*C-A*D) l := by
  have e := (b.mul c).sub (a.mul d)
  rw [show s*B*(s*C)-s*A*(s*D) = s^2*(B*C-A*D) by ring] at e
  have f := e.mul_left (t^2)
  rw [show t^2*(s^2*(B*C-A*D)) = (s*t)^2*(B*C-A*D) by ring] at f
  have g := f.trans ((unit.pow 2).mul_right (B*C-A*D))
  rw [one_pow,one_mul] at g
  symm
  apply Int.ofNat_inj.mp
  apply Int.gcd_greatest (Int.natCast_nonneg _) _ (Int.gcd_dvd_right _ _)
  · intro z zx zl
    exact Int.dvd_coe_gcd ((g.of_dvd zl).dvd_iff.mp (dvd_mul_of_dvd_right zx _)) zl
  · exact (e.of_dvd (Int.gcd_dvd_right _ _)).dvd_iff.mpr
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)

/-- A positive right side forces a positive leading coefficient
in the fixed-product reconstruction. -/
theorem fixedProductCount (s : Finset (ℤ × ℤ)) {a n k t c l : ℤ}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) (hc : 0 < c) (hl : 0 < l)
    (pos : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2)
    (eq : ∀ p ∈ s, a*p.1*p.2 = n*k*(t*p.1+c*p.2)+l) :
    s.card ≤ cap (n^2*k^2*t*c+a*l) := by
  by_cases he : s.Nonempty
  · obtain ⟨p,hp⟩ := he
    obtain ⟨pr,ps⟩ := pos p hp
    have ha : 0 < a := by
      have h : 0 < a*p.1*p.2 := by rw [eq p hp]; positivity
      exact pos_of_mul_pos_left (pos_of_mul_pos_left h ps.le) pr.le
    have e : (-n*k*c)*(-n*k*t)-a*(-l) = n^2*k^2*t*c+a*l := by ring
    rw [← e]
    apply bilinear s ha.ne' (by rw [e]; positivity)
    intro q hq
    linear_combination eq q hq
  · simp [not_nonempty_iff_eq_empty.mp he]

end ErdosStraus.FourElimination
