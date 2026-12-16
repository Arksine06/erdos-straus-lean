import UpstreamTarget
import Mathlib.Tactic.Ring

/-!
# A norm of discriminant twenty with a divisible neighbour

The input is a representation x² = p + 5y² with y dividing x + 1.
The quotient h selects one of three factorizations.  The argument
does not assert that every prime admits such a representation.
-/

namespace ErdosStraus.NormFive

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p x y h a k Q R : ℕ}

/-- Recover the second parameter without truncated subtraction.  The
same scaling factor c occurs in all three denominators. -/
theorem recoverScaled {c : ℕ} (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) (hk : 0 < k)
    (step : Q + 1 = 4*c*a*k) (prod : Q*R = p + 4*c*a^2) :
    ∃ b : ℕ, a+b = k*R ∧ Q*b = k*p+a ∧
      Decomposition p (c*a*b) (p*c*k*a) (p*c*k*b) := by
  have e : Q*(k*R) = Q*a+(k*p+a) := by
    calc
      _ = k*(Q*R) := by ring
      _ = (4*c*a*k)*a+k*p := by rw [prod]; ring
      _ = _ := by rw [← step]; ring
  have lt : a < k*R := Nat.lt_of_mul_lt_mul_left (by omega : Q*a < Q*(k*R))
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le lt.le
  have pos : 0 < b := by omega
  rw [hb, Nat.mul_add] at e
  have eq := Nat.add_left_cancel e
  have bal : 4*c*a*k*b = k*p+a+b := by
    rw [← step, Nat.add_mul, eq, Nat.one_mul]
  have hpk := Nat.mul_pos (Nat.mul_pos hp hc) hk
  refine ⟨b,hb.symm,eq,Nat.mul_pos (Nat.mul_pos hc ha) pos,
    Nat.mul_pos hpk ha,Nat.mul_pos hpk pos,?_⟩
  calc
    _ = p^2*c^2*k*a*b*(4*c*a*k*b) := by ring
    _ = _ := by rw [bal]; ring

/-- The case with scaling factor one. -/
theorem recover (hp : 0 < p) (ha : 0 < a) (hk : 0 < k)
    (step : Q + 1 = 4*a*k) (prod : Q*R = p + 4*a^2) :
    ∃ b : ℕ, a+b = k*R ∧ Q*b = k*p+a ∧
      Decomposition p (a*b) (p*k*a) (p*k*b) := by
  simpa only [Nat.mul_one,Nat.one_mul] using
    (recoverScaled (Q := Q) (R := R) hp (show 0 < 1 by decide) ha hk step prod)

theorem evenY {d : ℕ} (r : p % 4 = 1) (rd : d % 4 = 1)
    (norm : x^2 = p + d*y^2) :
    y % 2 = 0 := by
  have sq (z : ℕ) : z^2 % 4 = z % 2 := by
    rw [pow_two, Nat.mul_mod]
    rcases (show z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 by omega)
      with e | e | e | e <;> rw [e] <;> omega
  have e := congrArg (fun n : ℕ => n % 4) norm
  change x^2 % 4 = (p + d*y^2) % 4 at e
  rw [sq x, Nat.add_mod, r, Nat.mul_mod d, rd, sq y] at e
  omega

theorem splitProduct {s W B : ℕ} (large : s ≤ x)
    (norm : x^2 = p + W) (rest : W = s^2 + B) :
    (x+s)*(x-s) = p + B := by
  apply Nat.add_right_cancel (m := s^2)
  calc
    _ = x^2 := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le large
      rw [hd, Nat.add_sub_cancel_left]
      ring
    _ = _ := by rw [norm,rest]; ring

/-- The quotient selects the shift 2, 1 or -1.  In the last case the
smaller factor is the one used for the congruence. -/
theorem factors (r : p % 4 = 1) (hy : 0 < y)
    (neighbour : x+1 = h*y) (norm : x^2 = p + 5*y^2) :
    ∃ a k Q R : ℕ, 0 < a ∧ 0 < k ∧ Q+1 = 4*a*k ∧ Q*R = p + 4*a^2 := by
  have large : 2*y < x := by
    by_contra! le
    have e := Nat.mul_self_le_mul_self le
    rw [← pow_two, ← pow_two, mul_pow, norm] at e
    omega
  have hh : 2 < h := Nat.lt_of_mul_lt_mul_right (by omega : 2*y < h*y)
  by_cases parity : h % 2 = 0
  · obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero (evenY r (by decide : 5 % 4 = 1) norm)
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero parity
    refine ⟨u,v+1,x+2*y,x-2*y,by omega,by omega,?_,
      splitProduct large.le norm (by rw [hu]; ring)⟩
    rw [show x+2*y+1 = (x+1)+2*y by ring,neighbour,hu,hv]
    ring
  have small := splitProduct (show y ≤ x by omega) norm
    (show 5*y^2 = y^2 + 4*y^2 by ring)
  by_cases rem : h % 4 = 3
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : (h+1) % 4 = 0)
    refine ⟨y,k,x+y,x-y,hy,by omega,?_,small⟩
    rw [show x+y+1 = (x+1)+y by ring,neighbour,
      show h*y+y = (h+1)*y by ring,hk]
    ring
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : (h-1) % 4 = 0)
  have hv : h = 4*k+1 := by omega
  refine ⟨y,k,x-y,x+y,hy,by omega,?_,by rw [Nat.mul_comm]; exact small⟩
  rw [hv,Nat.add_mul,Nat.one_mul] at neighbour
  rw [show 4*y*k = 4*k*y by ring]
  omega

/-- A positive decomposition for every input satisfying the norm
condition and the divisibility condition, without primality. -/
theorem decompose (r : p % 4 = 1) (hy : 0 < y)
    (neighbour : x+1 = h*y) (norm : x^2 = p + 5*y^2) :
    ∃ a k b : ℕ, Decomposition p (a*b) (p*k*a) (p*k*b) := by
  obtain ⟨a,k,Q,R,ha,hk,step,prod⟩ := factors r hy neighbour norm
  obtain ⟨b,_,_,w⟩ := recover (by omega : 0 < p) ha hk step prod
  exact ⟨a,k,b,w⟩

/-- For primes this is the strictly ordered rational target. -/
theorem ordered (hp : p.Prime) (r : p % 4 = 1) (hy : 0 < y)
    (div : y ∣ x+1) (norm : x^2 = p + 5*y^2) : OrderedTarget p := by
  obtain ⟨h,eq⟩ := div
  obtain ⟨a,k,b,w⟩ := decompose r hy (eq.trans (Nat.mul_comm y h)) norm
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors r hp.eq_one_or_self_of_dvd w)

end ErdosStraus.NormFive
