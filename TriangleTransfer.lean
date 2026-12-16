import UniversalGlue
import FiveTransfers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring a three-variable representation

These lemmas separate the construction of a source from the arithmetic
conditions at the target. They require no primality assumptions.
-/

namespace ErdosStraus.TriangleTransfer

open ErdosStraus.Universal

variable {u x y C H J p k X Y Z : ℕ}

/-- A representation gives an explicit decomposition at the product. -/
theorem triangleSource (hu : 0 < u) (hx : 0 < x) (hy : 0 < y)
    (tri : u*x + u*y + x*y = 4*C) :
    Decomposition (u*x*y) (C*u) (C*x) (C*y) := by
  have hC : 0 < C := by
    have ht : 0 < u*x + u*y + x*y := by positivity
    omega
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = (u*x*y*C^2) * (4*C) := by ring
    _ = (u*x*y*C^2) * (u*x + u*y + x*y) := by rw [tri]
    _ = _ := by ring

/-- The two adjacent sums encode the same representation. -/
theorem triangleFactors (tri : u*x + u*y + x*y = 4*C) :
    (u+x)*(u+y) = u^2 + 4*C := by
  rw [← tri]
  ring

/-- A shear preserves the determinant. The equivalence includes descent
when the coordinates after subtraction are known to be nonnegative. -/
theorem shearIff :
    H*(J + 2*k*p + k^2*H) = (p+k*H)^2 + 4*C ↔
    H*J = p^2 + 4*C := by
  constructor <;> intro eq <;> nlinarith only [eq]

/-- The two divisibility witnesses at four reduce the norm to one equation. -/
theorem targetEquation (norm : H*J = p^2 + 4*C)
    (left : H+p = 4*X) (right : J+p = 4*Y) :
    4*X*Y = p*(X+Y) + C := by
  have h : (4*X)*(4*Y) = (H+p)*(J+p) := by rw [left, right]
  nlinarith only [norm, h, congrArg (fun t : ℕ => t*p) left,
    congrArg (fun t : ℕ => t*p) right]

/-- The last quotient supplies the third denominator. -/
theorem target (hp : 0 < p) (norm : H*J = p^2 + 4*C)
    (left : H+p = 4*X) (right : J+p = 4*Y) (quotient : C*Z = X*Y) :
    Decomposition p X Y (p*Z) := by
  have hx : 0 < X := by omega
  have hy : 0 < Y := by omega
  have hz : 0 < Z := by
    by_contra! hn
    have iz : Z = 0 := by omega
    have hxy : 0 < X*Y := by positivity
    rw [iz, mul_zero] at quotient
    omega
  refine ⟨hx, hy, by positivity, ?_⟩
  calc
    _ = (4*X*Y)*(p*Z) := by ring
    _ = (p*(X+Y) + C)*(p*Z) := by rw [targetEquation norm left right]
    _ = p*(C*Z + X*(p*Z) + Y*(p*Z)) := by ring
    _ = _ := by rw [quotient]

/-- Starting with a triangle, one shear and three supplied quotients
suffice to reconstruct the target decomposition. -/
theorem targetFromTriangle (hu : 0 < u) (tri : u*x + u*y + x*y = 4*C)
    (step : p = u + k*(u+x))
    (left : (u+x)+p = 4*X)
    (right : ((u+y) + 2*k*u + k^2*(u+x))+p = 4*Y)
    (quotient : C*Z = X*Y) :
    Decomposition p X Y (p*Z) := by
  have hp : 0 < p := by omega
  apply target hp _ left right quotient
  rw [step]
  exact shearIff.mpr (triangleFactors tri)

section ShortShift

variable {m b a c D w L : ℕ}

/-- A positive shift shorter than the modulus singles out one multiplier. -/
theorem uniqueMultiplier (eq : m*a = p+H) (pos : 0 < H) (short : H < m) :
    p < m*a ∧ m*a < p+m ∧
    ∀ j : ℕ, p < m*j → m*j < p+m → j = a := by
  refine ⟨by omega, by omega, ?_⟩
  intro j lo hi
  rcases lt_trichotomy j a with lt | same | gt
  · have step := Nat.mul_le_mul_left m (show j+1 ≤ a by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    omega
  · exact same
  · have step := Nat.mul_le_mul_left m (show a+1 ≤ j by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    omega

/-- The only possible multiplier can be computed without testing divisors. -/
theorem multiplierFormula (eq : m*a = p+H) (pos : 0 < H) (short : H < m) :
    a = p / m + 1 := by
  have divmod := Nat.div_add_mod p m
  have rem := Nat.mod_lt p (by omega : 0 < m)
  have left : p < m*(p/m+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have top : m*(p/m+1) ≤ m*a := Nat.mul_le_mul_left m (by
    by_contra! lt
    have step := Nat.mul_le_mul_left m (show a ≤ p/m by omega)
    omega)
  exact ((uniqueMultiplier eq pos short).2.2 _ left (by omega)).symm

/-- The second product is strictly larger unless the two shifts coincide. -/
theorem shortGap (factor : m*b = D) (det : D = p+w) (eq : m*a = p+H)
    (short : H < m) (different : H ≠ w) :
    a < b ∧ H+m ≤ w := by
  have lt : a < b := by
    rcases lt_trichotomy a b with lt | same | gt
    · exact lt
    · rw [same] at eq
      omega
    · have step := Nat.mul_le_mul_left m (show b+1 ≤ a by omega)
      rw [Nat.mul_add, Nat.mul_one] at step
      omega
  have step := Nat.mul_le_mul_left m (show a+1 ≤ b by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  exact ⟨lt, by omega⟩

/-- The cubic estimate forces the shift below the modulus. -/
theorem shortOfCubic (factor : m*b = D) (det : D = p+w)
    (bound : H ≤ 4*L*b^2) (small : 4*L*b^3 < p) : H < m := by
  by_contra! ge
  have step : m*b ≤ 4*L*b^3 := by
    calc
      _ ≤ (4*L*b^2)*b := Nat.mul_le_mul_right b (ge.trans bound)
      _ = _ := by ring
  omega

/-- The first pattern recovers the target from the single multiplier.
No primality assumption or upper bound on the shift is needed here. -/
theorem recoverMultiplier (hp : 0 < p) (modulus : m = 4*c*b)
    (eq : m*a = p+H) (hit : H ∣ a*p+b) :
    ∃ y z, Decomposition p (c*a*b) y z := by
  have prod : 0 < m*a := by omega
  have ha := Nat.pos_of_mul_pos_left prod
  have mb : 0 < 4*c*b := by rw [← modulus]; exact Nat.pos_of_mul_pos_right prod
  have hb := Nat.pos_of_mul_pos_left mb
  have hc := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right mb)
  refine ErdosStraus.FiveTransfers.firstPattern (H := H) hp ha hb hc ?_ rfl ?_
  · rw [← eq, modulus]
    ring
  · rwa [Nat.mul_comm p a]

end ShortShift

end ErdosStraus.TriangleTransfer
