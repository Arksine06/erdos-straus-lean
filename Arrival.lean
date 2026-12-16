import SourceLift

/-! # Passing from a quadratic representation to a first-pattern lift

The representation and its linear companion give a root modulo the shift.
After removing a common factor from the endpoint and the target quotient,
one exact divisibility condition remains. No existence of a compatible
representation for every input is assumed.
-/

namespace ErdosStraus.Arrival
open ErdosStraus.SourceLift ErdosStraus.Universal ErdosStraus.Upstream

variable {A t L c y a z p W m r V K : ℕ}

/-- Cancel the square of the invertible coordinate in the norm identity. -/
theorem rootOfNorm (norm : A*t = L^2+c*y^2) (line : 2*L*a = t*z+y)
    (unit : Nat.Coprime L t) : t ∣ 4*c*a^2+1 := by
  apply (unit.symm.pow_right 2).dvd_of_dvd_mul_left
  refine ⟨A+c*t*z^2+2*c*y*z, ?_⟩
  calc
    _ = L^2+c*(2*L*a)^2 := by ring
    _ = L^2+c*y^2+t*(c*t*z^2+2*c*y*z) := by rw [line]; ring
    _ = _ := by rw [← norm]; ring

/-- The quotient test is exact for this endpoint and shift. -/
theorem hitIff (hc : 0 < c) (hm : 0 < m) (shift : p+t = 4*c*W)
    (left : a = m*r) (right : W = m*V) :
    r ∣ V ↔ ∃ K, p+t = 4*c*a*K := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [shift, left, right, hk]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (show 0 < 4*c*m by positivity) ?_⟩
    calc
      _ = 4*c*W := by rw [right]; ring
      _ = 4*c*a*k := shift.symm.trans hk
      _ = _ := by rw [left]; ring

/-- The same identity constructs either a source (K = 1) or its lift. -/
theorem rowOfRoot (hp : 0 < p) (ht : 0 < t) (hc : 0 < c) (ha : 0 < a)
    (root : t ∣ 4*c*a^2+1) (hit : p+t = 4*c*a*K) :
    ∃ s d, 4*c*a^2+1 = t*s ∧ a+d = K*s ∧ 4*c*a*d = p*s+1 ∧
      Row p c a d K s 1 := by
  obtain ⟨s, hs⟩ := root
  have hK : 0 < K := Nat.pos_of_ne_zero (by intro h; rw [h, Nat.mul_zero] at hit; omega)
  have sp : 0 < s := Nat.pos_of_ne_zero (by intro h; rw [h, Nat.mul_zero] at hs; omega)
  have e : 4*c*a*(K*s) = 4*c*a*a+(p*s+1) := by
    calc
      _ = (p+t)*s := by rw [hit]; ring
      _ = _ := by rw [Nat.add_mul, ← hs]; ring
  have lt : a < K*s := Nat.lt_of_mul_lt_mul_left (by
    rw [e]
    omega : 4*c*a*a < 4*c*a*(K*s))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le lt.le
  have dp : 0 < d := by omega
  have bal : 4*c*a*d = p*s+1 := by rw [hd, Nat.mul_add] at e; omega
  exact ⟨s, d, hs, hd.symm, bal, hc, ha, dp, hK, sp, hd.symm, Or.inl ⟨rfl, bal⟩⟩

/-- An actual quotient hit gives the ordered rational target for a prime. -/
theorem orderedOfHit (hp : p.Prime) (res : p % 4 = 1)
    (ht : 0 < t) (hc : 0 < c) (ha : 0 < a) (hm : 0 < m)
    (norm : A*t = L^2+c*y^2) (line : 2*L*a = t*z+y) (unit : Nat.Coprime L t)
    (shift : p+t = 4*c*W) (left : a = m*r) (right : W = m*V)
    (hit : r ∣ V) : OrderedTarget p := by
  obtain ⟨k, hk⟩ := (hitIff hc hm shift left right).mp hit
  obtain ⟨_, _, _, _, _, row⟩ := rowOfRoot hp.pos ht hc ha (rootOfNorm norm line unit) hk
  exact row.ordered hp res

/-- If the source is already in the small range, the reduced divisibility
test witnesses the precise smaller-input predicate used for one-end lifts. -/
theorem smallerOfHit {q : ℕ} (res : p % 4 = 1)
    (ht : 0 < t) (hc : 0 < c) (ha : 0 < a) (hm : 0 < m)
    (norm : A*t = L^2+c*y^2) (line : 2*L*a = t*z+y) (unit : Nat.Coprime L t)
    (shift : p+t = 4*c*W) (left : a = m*r) (right : W = m*V)
    (src : q+t = 4*c*a) (lo : 1 < q) (hi : 2*q < p)
    (hit : r ∣ V) : FromSmaller p := by
  obtain ⟨k, hk⟩ := (hitIff hc hm shift left right).mp hit
  obtain ⟨s, d, _, _, _, row⟩ := rowOfRoot (by omega : 0 < q) ht hc ha
    (rootOfNorm norm line unit) (K := 1) (by rw [Nat.mul_one, src])
  have step : 4*c*a ∣ p-q := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k =>
      rw [Nat.mul_succ] at hk
      exact ⟨k, by omega⟩
  obtain ⟨k, he⟩ := step
  have residue : q % 4 = 1 := by
    rw [show 4*c*a*k = 4*(c*a*k) by ring] at he
    omega
  exact ⟨q, c, a, d, 1, s, 1, lo, hi, residue, row,
    Or.inl ⟨k, by rw [Nat.mul_one, he]⟩⟩

end ErdosStraus.Arrival
