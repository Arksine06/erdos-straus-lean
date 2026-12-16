import UniversalGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Complementary factors in the quadratic descent

The two representatives have opposite parity. The identities below use
only their exact products. No existence of a successful orbit is assumed.
-/

namespace ErdosStraus.QuadraticDescent

open ErdosStraus.Universal

variable {A B S R p u v k X V : ℕ}

/-- The stopping condition puts the modulus below the square-root scale. -/
theorem stopBound (factor : A * S = p + v^2) (small : v ≤ A)
    (stop : A + 2*v ≤ S) : A^2 ≤ p := by
  nlinarith [Nat.mul_le_mul_left A stop, Nat.mul_le_mul_left v small]

/-- A lower bound on the even representative sharpens the stopping bound.
Use k = 2 for a nonzero even representative and k = 4 if 2 was excluded. -/
theorem shiftedStopBound (factor : A * S = p + v^2) (small : v ≤ A)
    (stop : A + 2*v ≤ S) (lower : k ≤ v) :
    (A + k)^2 ≤ p + 2*k^2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lower
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le small
  nlinarith [Nat.mul_le_mul_left (k + j + i) stop]

/-- The two complementary factors are tied by an exact linear relation. -/
theorem complementIdentity (pos : 0 < A) (paired : u + v = A)
    (even : A * S = p + v^2) (odd : 2 * A * R = p + u^2) :
    S + A = 2*R + 2*v := by
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [← paired] at even odd ⊢
  nlinarith

/-- If the modulus is above the square-root scale, the odd move decreases it. -/
theorem strictOddDescent (pos : 0 < A) (paired : u + v = A)
    (even : A * S = p + v^2) (odd : 2 * A * R = p + u^2)
    (large : p < A^2) : R < A := by
  have h := complementIdentity pos paired even odd
  by_contra! hn
  exact (Nat.not_le_of_lt large) (stopBound even (by omega) (by omega))

/-- The odd recovery rule, with the exact quotients supplied as witnesses. -/
theorem oddRecovery (hp : 0 < p) (hA : 0 < A) (hV : 0 < V)
    (root : p + u^2 = 2*A*B) (shift : p + B = 4*X) (label : X = u^2*V) :
    Decomposition p X (2*A*X) (2*p*A*V) := by
  have hX : 0 < X := by omega
  refine ⟨hX, by positivity, by positivity, ?_⟩
  calc
    _ = (2*p*A*X*V)*(2*A*(4*X)) := by ring
    _ = (2*p*A*X*V)*(2*A*p + 2*A*B) := by rw [← shift]; ring
    _ = (2*p*A*X*V)*(2*A*p + (p + u^2)) := by rw [root]
    _ = _ := by rw [label]; ring

/-- The even recovery rule. The witness b equals k*B - a. -/
theorem evenRecovery {a b : ℕ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (root : p + 4*a^2 = A*B) (factor : A + 1 = 4*a*k)
    (sum : a+b = k*B) : Decomposition p (a*b) (p*k*a) (p*k*b) := by
  have aux : 4*a*b = p+B := by
    nlinarith [congrArg (fun t : ℕ => t*B) factor,
      congrArg (fun t : ℕ => 4*a*t) sum]
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = (p^2*k*a*b)*(k*(4*a*b)) := by ring
    _ = (p^2*k*a*b)*(p*k+(a+b)) := by rw [aux, sum]; ring
    _ = _ := by ring

section Signed

variable {q L d D z x y x' v w p S S' : ℤ}

/-- Transfer the norm identity to a single quadratic form. Coordinates
may be negative, even though the output modulus is positive in applications. -/
theorem normTransfer (hq : q ≠ 0) (root : q*S = v^2+p)
    (coordinate : z = q*x + v*y) (shared : q*L*d*D = z^2+p*y^2) :
    q*x^2 + 2*v*x*y + S*y^2 = d*L*D := by
  apply mul_left_cancel₀ hq
  calc
    _ = (q*x+v*y)^2 + (q*S)*y^2 - v^2*y^2 := by ring
    _ = z^2+p*y^2 := by rw [root, ← coordinate]; ring
    _ = _ := by rw [← shared]; ring

/-- Two integral representations of the same norm give both complementary
factors, hence the respective divisibility statements, without dividing by d. -/
theorem sharedNormTransfer (hq : q ≠ 0) (hL : L ≠ 0)
    (root : q*S = v^2+p) (root' : L*S' = w^2+p)
    (coordinate : z = q*x + v*y) (coordinate' : z = L*x' + w*y)
    (shared : q*L*d*D = z^2+p*y^2) :
    q*x^2 + 2*v*x*y + S*y^2 = d*L*D ∧
    L*x'^2 + 2*w*x'*y + S'*y^2 = d*q*D := by
  exact ⟨normTransfer hq root coordinate shared,
    normTransfer hL root' coordinate' (by rw [mul_comm L q]; exact shared)⟩

end Signed

end ErdosStraus.QuadraticDescent
