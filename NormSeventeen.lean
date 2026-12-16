import NormFive

/-!
# A norm of discriminant sixty-eight with a divisible neighbour

Given x² = p + 17y² and x+1 = hy, the parity of h and its odd
residue modulo eight determine a shift from 4, ±1 and ±3.
The theorem requires the representation and the divisibility together.
-/

namespace ErdosStraus.NormSeventeen

open ErdosStraus.Universal ErdosStraus.Upstream
open ErdosStraus.NormFive (recoverScaled evenY splitProduct)

variable {p x y h t c a : ℕ}

/-- For odd h, either sign of a shift is allowed. Only the assignment
of the two factors to Q and R changes. -/
private theorem signedFactors (neighbour : x+1 = h*y)
    (norm : x^2 = p + 17*y^2) (large : t*y ≤ x) (lt : t < h)
    (lift : 4*c*a = 8*y) (rest : 17*y^2 = (t*y)^2 + 4*c*a^2)
    (sign : (h+t) % 8 = 0 ∨ (h-t) % 8 = 0) :
    ∃ k Q R : ℕ, 0 < k ∧ Q+1 = 4*c*a*k ∧ Q*R = p + 4*c*a^2 := by
  have prod := splitProduct large norm rest
  rcases sign with add | sub
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero add
    refine ⟨k,x+t*y,x-t*y,by omega,?_,prod⟩
    rw [show x+t*y+1 = (x+1)+t*y by ring,neighbour,← Nat.add_mul,hk,lift]
    ring
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero sub
  have hv : h = 8*k+t := by omega
  refine ⟨k,x-t*y,x+t*y,by omega,?_,by rw [Nat.mul_comm]; exact prod⟩
  rw [hv,Nat.add_mul] at neighbour
  rw [lift,show 8*y*k = 8*k*y by ring]
  omega

/-- In the even case take c = 1 and a = y/2. For the two pairs of
odd residues take (c,a) = (1,2y) and (2,y), respectively. -/
theorem factors (r : p % 4 = 1) (hy : 0 < y)
    (neighbour : x+1 = h*y) (norm : x^2 = p + 17*y^2) :
    ∃ c a k Q R : ℕ, 0 < c ∧ 0 < a ∧ 0 < k ∧
      Q+1 = 4*c*a*k ∧ Q*R = p + 4*c*a^2 := by
  have large : 4*y < x := by
    by_contra! le
    have e := Nat.mul_self_le_mul_self le
    rw [← pow_two, ← pow_two, mul_pow, norm] at e
    omega
  have hh : 4 < h := Nat.lt_of_mul_lt_mul_right (by omega : 4*y < h*y)
  by_cases parity : h % 2 = 0
  · obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero (evenY r (by decide : 17 % 4 = 1) norm)
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero parity
    refine ⟨1,u,v+2,x+4*y,x-4*y,by decide,by omega,by omega,?_,
      splitProduct large.le norm (by rw [hu]; ring)⟩
    rw [show x+4*y+1 = (x+1)+4*y by ring,neighbour,hu,hv]
    ring
  by_cases rem : h % 8 = 1 ∨ h % 8 = 7
  · obtain ⟨k,Q,R,hk,step,prod⟩ := signedFactors (t := 1) (c := 1) (a := 2*y)
      neighbour norm (by omega) (by omega) (by ring) (by ring) (by omega)
    exact ⟨1,2*y,k,Q,R,by decide,by omega,hk,step,prod⟩
  obtain ⟨k,Q,R,hk,step,prod⟩ := signedFactors (t := 3) (c := 2) (a := y)
    neighbour norm (by omega) (by omega) (by ring) (by ring) (by omega)
  exact ⟨2,y,k,Q,R,by decide,hy,hk,step,prod⟩

/-- The recovered denominators include the scaling factor c even
when the shift has absolute value three. No primality is needed. -/
theorem decompose (r : p % 4 = 1) (hy : 0 < y)
    (neighbour : x+1 = h*y) (norm : x^2 = p + 17*y^2) :
    ∃ c a k b : ℕ, Decomposition p (c*a*b) (p*c*k*a) (p*c*k*b) := by
  obtain ⟨c,a,k,Q,R,hc,ha,hk,step,prod⟩ := factors r hy neighbour norm
  obtain ⟨b,_,_,w⟩ := recoverScaled (by omega : 0 < p) hc ha hk step prod
  exact ⟨c,a,k,b,w⟩

/-- For primes the three denominators can be strictly ordered. -/
theorem ordered (hp : p.Prime) (r : p % 4 = 1) (hy : 0 < y)
    (div : y ∣ x+1) (norm : x^2 = p + 17*y^2) : OrderedTarget p := by
  obtain ⟨h,eq⟩ := div
  obtain ⟨c,a,k,b,w⟩ := decompose r hy (eq.trans (Nat.mul_comm y h)) norm
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors r hp.eq_one_or_self_of_dvd w)

end ErdosStraus.NormSeventeen
