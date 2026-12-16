import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An odd multiple of the input from two shifts

The two shifts are p+32 and 64p+1.  The inverse congruence supplies
two integral quotients. Eliminating the higher degree terms gives
an odd multiple of p. All variables and both quotients are signed.
-/

namespace ErdosStraus.CrossShiftCarry

variable {p Q Q' P c G r L : ℤ}

/-- The first of the two coefficients after eliminating the shifts. -/
def M (P c G r L : ℤ) : ℤ := 64*c*G*r-P-2*L

/-- The final coefficient of the input. -/
def D (P c G r L : ℤ) : ℤ := 64*(M P c G r L*r-G*L)+2049*L

/-- The expression whose absolute value must be at least the input. -/
def residual (P c G r L : ℤ) : ℤ :=
  2048*c*G^2+4096*c*G*r+64*L*r^2-2049*r*(M P c G r L+2*L)-65568*c*G

/-- First extract K from the inverse congruence. Taking L = 32c-Kr
avoids any modular cancellation of r. -/
theorem carries (prod : P*Q = c*((p+32)*(64*p+1)))
    (inv : Q*Q' ≡ 1 [ZMOD p]) (link : Q'*r = p+G) :
    ∃ K L : ℤ, K*p = 32*c*Q'-P ∧ L*p = P*r-32*c*G ∧ L+K*r = 32*c := by
  obtain ⟨e,he⟩ := Int.modEq_iff_dvd.mp inv.symm
  let k := P*e-c*Q'*(64*p+2049)
  have hk : k*p = 32*c*Q'-P := by
    unfold k
    linear_combination -P*he + Q'*prod
  refine ⟨k,32*c-k*r,hk,?_,by ring⟩
  linear_combination -r*hk - 32*c*link

/-- The first cancellation only needs p to be nonzero. -/
theorem firstIdentity (hp : p ≠ 0) (prod : P*Q = c*((p+32)*(64*p+1)))
    (cross : G*Q*r = p*G+(p+r)^2) (carry : L*p = P*r-32*c*G) :
    M P c G r L*p = G*(P+64*c-2049*c*r)+L*r := by
  apply mul_left_cancel₀ hp
  unfold M
  linear_combination P*cross - G*r*prod - (2*p+r)*carry

/-- The second cancellation is an integer polynomial identity. -/
theorem secondIdentity (carry : L*p = P*r-32*c*G)
    (first : M P c G r L*p = G*(P+64*c-2049*c*r)+L*r) :
    p*D P c G r L = residual P c G r L := by
  unfold D residual M
  unfold M at first
  linear_combination 64*r*first + (2049-64*G)*carry

/-- The product Lp is odd, hence both L and p are odd.  Neither
primality nor a parity assumption on G is needed. -/
theorem oddCarries (hP : Odd P) (hr : Odd r) (carry : L*p = P*r-32*c*G) :
    Odd L ∧ Odd p := by
  apply Int.odd_mul.mp
  rw [carry, Int.odd_iff, show 32*c*G = 32*(c*G) by ring]
  have := Int.odd_iff.mp (Int.odd_mul.mpr ⟨hP,hr⟩)
  omega

theorem oddM (hP : Odd P) : Odd (M P c G r L) := by
  rw [M, Int.odd_iff, show 64*c*G*r = 64*(c*G*r) by ring]
  have := Int.odd_iff.mp hP
  omega

theorem oddD (hP : Odd P) (hr : Odd r) (carry : L*p = P*r-32*c*G) :
    Odd (D P c G r L) := by
  have := Int.odd_iff.mp (oddCarries hP hr carry).1
  rw [D, Int.odd_iff]
  omega

/-- An odd coefficient cannot give a multiple strictly between -p and p. -/
theorem lowerBound (hp : 0 < p) (hD : Odd (D P c G r L))
    (identity : p*D P c G r L = residual P c G r L) :
    p ≤ |residual P c G r L| := by
  have nz : D P c G r L ≠ 0 := by
    intro z
    rw [z] at hD
    exact Int.not_odd_zero hD
  have pos : 0 < |D P c G r L| := abs_pos.mpr nz
  rw [← identity, abs_mul, abs_of_pos hp]
  exact le_mul_of_one_le_right hp.le (by omega)

/-- The complete obstruction. Only positivity of p, oddness of P and r,
and the four relations between the two shifts are assumed. -/
theorem obstruction (hp : 0 < p) (hP : Odd P) (hr : Odd r)
    (prod : P*Q = c*((p+32)*(64*p+1))) (inv : Q*Q' ≡ 1 [ZMOD p])
    (link : Q'*r = p+G) (cross : G*Q*r = p*G+(p+r)^2) :
    ∃ K L : ℤ, K*p = 32*c*Q'-P ∧ L*p = P*r-32*c*G ∧ L+K*r = 32*c ∧
      Odd (M P c G r L) ∧ Odd (D P c G r L) ∧
      M P c G r L*p = G*(P+64*c-2049*c*r)+L*r ∧
      p*D P c G r L = residual P c G r L ∧ p ≤ |residual P c G r L| := by
  obtain ⟨k,l,hk,hl,bal⟩ := carries prod inv link
  have first := firstIdentity hp.ne' prod cross hl
  have second := secondIdentity hl first
  have parity := oddD hP hr hl
  exact ⟨k,l,hk,hl,bal,oddM hP,parity,first,second,lowerBound hp parity second⟩

section Elimination

variable {A B C K q m d j : ℤ}

/-- Keep the coefficients of the quadratic polynomial arbitrary in
the next elimination. The lower case m, d, j name its three carries. -/
def F (A B C c L K j : ℤ) : ℤ :=
  A*c*j*(2*C*L+j)-B*L*K*j+A*C*L^3

/-- Recover the original factor from the two integral quotients. -/
theorem recoverFactor (first : K*p = C*c*q-P) (bal : L+K*r = C*c)
    (link : q*r = p+G) : P = L*q+G*K := by
  linear_combination K*link - q*bal + first

/-- Eliminate p without dividing by any of the three coefficients. -/
theorem quotientIdentity (hr : r ≠ 0) (bal : L+K*r = C*c)
    (em : m = A*c*G*r-P-2*L) (mp : m*p = G*(P+2*c*C-c*B*r)+L*r)
    (link : q*r = p+G) : m*q = A*c*G^2-B*c*G+2*G*K+L := by
  apply mul_left_cancel₀ hr
  linear_combination m*link + mp + G*em - 2*G*bal

/-- The extra carry gives an exact square relation. -/
theorem squareIdentity (hr : r ≠ 0) (ep : P = L*q+G*K) (bal : L+K*r = C*c)
    (em : m = A*c*G*r-P-2*L) (ed : d = A*(m*r-G*L)+B*L)
    (ej : j = d*r-C*(m+2*L)) (mp : m*p = G*(P+2*c*C-c*B*r)+L*r)
    (link : q*r = p+G) : G*(L*d+K*j) = C*(m+L)^2 := by
  have eq := quotientIdentity hr bal em mp link
  have aux : G*(c*d-K*(m+2*L)) = (m+L)^2 := by
    linear_combination G*c*ed - m*em + m*ep + L*eq
  linear_combination G*d*bal + G*K*ej + C*aux

/-- Divisibility by d follows with an explicit cofactor. -/
theorem factorOfSquare (bal : L+K*r = C*c)
    (ed : d = A*(m*r-G*L)+B*L) (ej : j = d*r-C*(m+2*L))
    (square : G*(L*d+K*j) = C*(m+L)^2) :
    F A B C c L K j = d*(A*c*j*r-(L*d+K*j)+B*L^2) := by
  unfold F
  linear_combination (L*d+K*j)*ed + A*m*j*bal + (A*c*j-A*m*L)*ej - A*L*square

/-- The two identities hold at every input satisfying the displayed
relations. No primality, positivity, or parity is needed here. -/
theorem elimination (hr : r ≠ 0) (ep : P = L*q+G*K) (bal : L+K*r = C*c)
    (em : m = A*c*G*r-P-2*L) (ed : d = A*(m*r-G*L)+B*L)
    (ej : j = d*r-C*(m+2*L)) (mp : m*p = G*(P+2*c*C-c*B*r)+L*r)
    (link : q*r = p+G) :
    G*(L*d+K*j) = C*(m+L)^2 ∧
      F A B C c L K j = d*(A*c*j*r-(L*d+K*j)+B*L^2) := by
  have square := squareIdentity hr ep bal em ed ej mp link
  exact ⟨square,factorOfSquare bal ed ej square⟩

end Elimination

/-- With the original coefficients, the last carry is odd as well. -/
def J (P c G r L : ℤ) : ℤ :=
  D P c G r L*r-32*(M P c G r L+2*L)

theorem oddJ (hD : Odd (D P c G r L)) (hr : Odd r) :
    Odd (J P c G r L) := by
  have := Int.odd_iff.mp (Int.odd_mul.mpr ⟨hD,hr⟩)
  rw [J,Int.odd_iff]
  omega

theorem oddF {K j : ℤ} (hL : Odd L) (hK : Odd K) (hj : Odd j) :
    Odd (F 64 2049 32 c L K j) := by
  have := Int.odd_iff.mp (Int.odd_mul.mpr ⟨Int.odd_mul.mpr ⟨hL,hK⟩,hj⟩)
  rw [F,Int.odd_iff,show 64*c*j*(2*32*L+j) = 64*(c*j*(2*32*L+j)) by ring,
    show 2049*L*K*j = 2049*(L*K*j) by ring]
  omega

private theorem absBound {x y z : ℤ} (odd : Odd z) (prod : z = x*y) :
    |x| ≤ |z| := by
  have hy : y ≠ 0 := by
    intro vanish
    rw [prod,vanish,mul_zero] at odd
    exact Int.not_odd_zero odd
  have pos : 0 < |y| := abs_pos.mpr hy
  rw [prod,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by omega)

/-- The signed factorization has nonzero left side. Thus the size of
the odd coefficient D is bounded by the size of the explicit cubic. -/
theorem oddFactorization {K : ℤ} (hP : Odd P) (hr : Odd r)
    (hk : K*p = 32*c*Q'-P) (hl : L*p = P*r-32*c*G) (bal : L+K*r = 32*c)
    (mp : M P c G r L*p = G*(P+64*c-2049*c*r)+L*r)
    (link : Q'*r = p+G) :
    Odd (J P c G r L) ∧ Odd (F 64 2049 32 c L K (J P c G r L)) ∧
      D P c G r L ∣ F 64 2049 32 c L K (J P c G r L) ∧
      |D P c G r L| ≤ |F 64 2049 32 c L K (J P c G r L)| := by
  have nz : r ≠ 0 := by
    intro z
    rw [z] at hr
    exact Int.not_odd_zero hr
  have hK : Odd K := by
    apply Int.Odd.of_mul_left (n := p)
    rw [hk,Int.odd_iff,show 32*c*Q' = 32*(c*Q') by ring]
    have := Int.odd_iff.mp hP
    omega
  have hJ := oddJ (oddD hP hr hl) hr
  have hF := oddF (c := c) (oddCarries hP hr hl).1 hK hJ
  have ep := recoverFactor hk bal link
  have factor := (elimination (A := 64) (B := 2049)
    (m := M P c G r L) (d := D P c G r L) (j := J P c G r L)
    nz ep bal rfl rfl rfl (by convert mp using 1; ring) link).2
  exact ⟨hJ,hF,⟨_,factor⟩,absBound hF factor⟩

section FurtherElimination

variable {A B C K m d j u e z i : ℤ}

/-- The two factors of Pj arise before taking any absolute values.
Here u stands for m+2L and B is the middle coefficient AC+1. -/
theorem productPJ (coef : B = A*C+1) (ep : P = A*c*G*r-u)
    (eu : u = m+2*L) (ed : d = A*(m*r-G*L)+B*L)
    (ej : j = d*r-C*u) (bal : C*c = L+K*r)
    (square : G*(c*d-K*u) = (m+L)^2) :
    P*j = (L*r-C*u)*(A*L*r-u) := by
  rw [ep,ej,eu]
  rw [eu] at square
  linear_combination A*r^2*square - A*G*r*(m+2*L)*bal -
    (m+2*L)*r*ed - L*r*(m+2*L)*coef

/-- Eliminate d using the previous cubic identity de = F. -/
theorem productJE (coef : B = A*C+1) (ee : e = A*c*j*r-L*d-K*j+B*L^2)
    (de : d*e = F A B C c L K j) :
    j*(e*(A*c*r-K)-A*c*L*(2*C*L+j)+B*L^2*K) = (e-L^2)*(e-A*C*L^2) := by
  unfold F at de
  linear_combination -e*ee + L*de - L^2*e*coef

/-- Both reductions modulo z are kept as exact signed equalities. -/
theorem reductionsZ (ez : z = G*K+m) (eu : u = m+2*L)
    (ed : d = A*(m*r-G*L)+B*L) (bal : C*c = L+K*r)
    (square : G*(c*d-K*u) = (m+L)^2) :
    L^2+z*u = G*c*d ∧ A*C*G*c-B*L+d = A*r*z := by
  constructor
  · rw [ez,eu]
    rw [eu] at square
    linear_combination -square
  · rw [ez]
    linear_combination ed + A*G*bal

/-- An identity for the additional carry in the large-r case. -/
theorem productIL (ez : z = G*K+m) (ed : d = A*(m*r-G*L)+B*L)
    (bal : C*c = L+K*r) (square : G*(c*d-K*(m+2*L)) = (m+L)^2)
    (ei : i = A*C*m*(2*z+L)-G*d*(A*z-B*K)) :
    i*L = G*K*d^2-A*C*m^2*z := by
  have aux := (reductionsZ ez rfl ed bal square).1
  linear_combination L*ei + A*C*m*aux + A*m*G*d*bal - G*d*K*ed - A*G*d*L*ez

/-- The shifted product equals Azj, which retains the entire factor z
even when z is composite. -/
theorem shiftedProduct (coef : B = A*C+1)
    (sq : L^2+z*u = G*c*d) (line : A*C*G*c-B*L+d = A*r*z)
    (ej : j = d*r-C*u) :
    (L-d)*(A*C*L-d) = A*z*j := by
  linear_combination A*C*sq + d*line + L*d*coef - A*z*ej

/-- The quotient is given explicitly. In particular the identity works
at z = 0 and does not use cancellation in a residue ring. -/
theorem productIZ {v : ℤ} (coef : B = A*C+1) (ez : z = G*K+m)
    (ei : i = A*C*m*(2*z+L)-G*d*(A*z-B*K))
    (ev : v = 2*A*C*m-A*G*d+B*d)
    (paired : (L-d)*(A*C*L-d) = A*z*j) :
    (i+d*m)*(i+A*C*d*m) =
      z*(A^2*C*m^2*j+v*(m*(2*A*C*L-B*d)+v*z)) := by
  have reduced : i = m*(A*C*L-B*d)+v*z := by
    rw [ei,ev]
    linear_combination -B*d*ez
  rw [reduced,coef]
  linear_combination A*C*m^2*paired

/-- Divisibility in the large-r case, using only the starting
coefficient relations. -/
theorem dividesIZ (coef : B = A*C+1) (ez : z = G*K+m)
    (ed : d = A*(m*r-G*L)+B*L) (ej : j = d*r-C*(m+2*L))
    (bal : C*c = L+K*r) (square : G*(c*d-K*(m+2*L)) = (m+L)^2)
    (ei : i = A*C*m*(2*z+L)-G*d*(A*z-B*K)) :
    z ∣ (i+d*m)*(i+A*C*d*m) := by
  obtain ⟨sq,line⟩ := reductionsZ ez rfl ed bal square
  have paired := shiftedProduct coef sq line ej
  exact ⟨_,productIZ coef ez ei rfl paired⟩

end FurtherElimination

end ErdosStraus.CrossShiftCarry
