import FullNorm
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! # Splitting the parameter of a fixed norm

For a factor pair of `p^2 + 4*N`, allowing all positive splittings
`N = d*c` gives an exact test on a single factor. The other factor and
the three resulting denominators do not depend on the splitting.
-/

namespace ErdosStraus.Norm

open ErdosStraus.Universal

/-- The denominator associated with a factor in the target class modulo four. -/
def quarterCoordinate (p Q : ℕ) : ℕ := (Q+p)/4

/-- The coordinates and integrality condition supplied by a particular splitting. -/
def AdmissibleSplit (p N Q R d c : ℕ) : Prop :=
  0 < d ∧ N = d*c ∧ ∃ K M : ℕ,
    (4*d)*K = Q+p ∧ (4*d)*M = R+p ∧ c ∣ p*d*K*M

private theorem scaledQuarter {p Q d K : ℕ} (first : (4*d)*K = Q+p) :
    quarterCoordinate p Q = d*K := by
  unfold quarterCoordinate
  rw [← first, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

/-- Every admissible splitting gives the same three denominators, in the
chosen order of the two complementary factors. -/
theorem denominatorsIndependentOfSplit {p N Q R d c K M : ℕ}
    (hd : 0 < d) (hN : N = d*c)
    (first : (4*d)*K = Q+p) (second : (4*d)*M = R+p) :
    d*K = quarterCoordinate p Q ∧ d*M = quarterCoordinate p R ∧
      (p*d*K*M)/c = (p * quarterCoordinate p Q * quarterCoordinate p R)/N := by
  rw [scaledQuarter first, scaledQuarter second, hN]
  refine ⟨rfl, rfl, ?_⟩
  rw [show p*(d*K)*(d*M) = d*(p*d*K*M) by ring,
    Nat.mul_div_mul_left _ _ hd]

/-- One factor tests all splittings at once. If there is any admissible
splitting, taking d = 1 already works for the same ordered factor pair. -/
theorem anySplitIffSquare {p N Q R : ℕ} (oddUnit : Nat.Coprime 4 p)
    (unit : N.Coprime p) (factor : Q*R = p^2+4*N) :
    (∃ d c : ℕ, AdmissibleSplit p N Q R d c) ↔
      4 ∣ Q+p ∧ N ∣ (quarterCoordinate p Q)^2 := by
  constructor
  · rintro ⟨d, c, hd, hN, K, M, first, second, integral⟩
    have uc : c.Coprime p := Nat.Coprime.of_dvd_left
      (hN ▸ Nat.dvd_mul_left c d) unit
    have fac : Q*R = p^2+(4*d)*c := by rw [factor, hN]; ring
    have budget := (oneCoordinateIff hd uc fac first second).mp integral
    refine ⟨⟨d*K, by rw [← first, Nat.mul_assoc]⟩, ?_⟩
    rw [scaledQuarter first, hN, show (d*K)^2 = d*(d*K^2) by ring]
    exact Nat.mul_dvd_mul_left d budget
  · rintro ⟨hit, budget⟩
    obtain ⟨K, first⟩ := hit
    obtain ⟨M, second⟩ := complementaryHit oddUnit factor ⟨K, first⟩
    have f : (4*1)*K = Q+p := by simpa using first.symm
    have g : (4*1)*M = R+p := by simpa using second.symm
    have fac : Q*R = p^2+(4*1)*N := by simpa using factor
    refine ⟨1, N, by decide, by simp, K, M, f, g, ?_⟩
    apply (oneCoordinateIff (by decide : 0 < 1) unit fac f g).mpr
    simpa [scaledQuarter f] using budget

/-- Successful square divisibility gives the explicitly normalized positive
denominators, with the same numerator p in the original equation. -/
theorem decompositionOfSquareBudget {p N Q R : ℕ} (hp : 0 < p)
    (oddUnit : Nat.Coprime 4 p) (unit : N.Coprime p)
    (factor : Q*R = p^2+4*N) (hit : 4 ∣ Q+p)
    (budget : N ∣ (quarterCoordinate p Q)^2) :
    Decomposition p (quarterCoordinate p Q) (quarterCoordinate p R)
      ((p * quarterCoordinate p Q * quarterCoordinate p R)/N) := by
  obtain ⟨d, c, hd, hN, K, M, first, second, integral⟩ :=
    (anySplitIffSquare oddUnit unit factor).mpr ⟨hit, budget⟩
  have fac : Q*R = p^2+(4*d)*c := by rw [factor, hN]; ring
  have lattice := (factorIffLattice (by omega : 0 < 4*d) first second).mp fac
  have hK : 0 < K := Nat.pos_of_mul_pos_left (show 0 < (4*d)*K by omega)
  have hM : 0 < M := Nat.pos_of_mul_pos_left (show 0 < (4*d)*M by omega)
  obtain ⟨x, y, z⟩ := denominatorsIndependentOfSplit hd hN first second
  rw [← z, ← x, ← y]
  exact fromLatticeDivisibility hp hd hK hM lattice integral

/-- Write B = 4*c*t and N = (B/4)*e*c. After a hit Q+p = B*j the
exact square budget becomes e | t*j^2, including shared primes of t and e. -/
theorem projectedSquareBudget {p Q c t e j : ℕ} (hc : 0 < c) (ht : 0 < t)
    (hit : Q+p = (4*(c*t))*j) :
    ((c*t)*e*c) ∣ (quarterCoordinate p Q)^2 ↔ e ∣ t*j^2 := by
  rw [scaledQuarter hit.symm,
    show ((c*t)*e*c) = (c^2*t)*e by ring,
    show ((c*t)*j)^2 = (c^2*t)*(t*j^2) by ring]
  exact Nat.mul_dvd_mul_iff_left (Nat.mul_pos (pow_pos hc _) ht)

/-- If e is coprime to the unused part t, its exponents are tested against
twice the corresponding exponents in j. -/
theorem projectedCoprimeSquareBudget {p Q c t e j : ℕ} (hc : 0 < c) (ht : 0 < t)
    (unit : e.Coprime t) (hit : Q+p = (4*(c*t))*j) :
    ((c*t)*e*c) ∣ (quarterCoordinate p Q)^2 ↔ e ∣ j^2 := by
  rw [projectedSquareBudget hc ht hit]
  exact ⟨unit.dvd_of_dvd_mul_left, fun h => h.trans (Nat.dvd_mul_left _ _)⟩

/-- For a squarefree a, writing the modulus as a*b^2 cuts the required
multiple from a*b^2 to a*b, even when a and b share primes. -/
theorem squareBudgetKernel {a b j : ℕ} (ha : Squarefree a) (hb : 0 < b) :
    a*b^2 ∣ j^2 ↔ a*b ∣ j := by
  constructor
  · intro h
    have bj : b ∣ j := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      ((Nat.dvd_mul_left (b^2) a).trans h)
    obtain ⟨k, rfl⟩ := bj
    have ak : a ∣ k^2 := (Nat.mul_dvd_mul_iff_left (pow_pos hb 2)).mp (by
      simpa only [Nat.mul_comm a (b^2), mul_pow] using h)
    have ak' := (ha.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ak
    simpa only [Nat.mul_comm a b] using Nat.mul_dvd_mul_left b ak'
  · rintro ⟨k, rfl⟩
    exact ⟨a*k^2, by ring⟩

/-- At a prime to the first power, the square test retains the exact
congruence. The small cofactor has its own square budget. -/
theorem singlePrimeBudget {u l j : ℕ} (prime : l.Prime) (unit : u.Coprime l) :
    u*l ∣ j^2 ↔ u ∣ j^2 ∧ l ∣ j := by
  have primeTest : l ∣ j^2 ↔ l ∣ j := by rw [pow_two, prime.dvd_mul, or_self]
  rw [← primeTest]
  exact ⟨fun h => ⟨(Nat.dvd_mul_right u l).trans h, (Nat.dvd_mul_left l u).trans h⟩,
    fun h => unit.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

/-- Every decomposition with the first two denominators prime to an odd
prime p recovers a positive norm parameter and a successful factor pair.
The three original denominators, including their given order, are preserved. -/
theorem normFromDecomposition {p x y z : ℕ} (prime : p.Prime) (oddUnit : Nat.Coprime 4 p)
    (hxUnit : ¬p ∣ x) (hyUnit : ¬p ∣ y) (dec : Decomposition p x y z) :
    ∃ N Q R : ℕ, 0 < N ∧ N.Coprime p ∧ Q*R = p^2+4*N ∧
      4 ∣ Q+p ∧ N ∣ (quarterCoordinate p Q)^2 ∧
      x = quarterCoordinate p Q ∧ y = quarterCoordinate p R ∧ z = (p*x*y)/N := by
  obtain ⟨hx, hy, hz, eqn⟩ := dec
  have balance : (4*x*y)*z = (p*(x+y))*z + p*x*y := by
    calc
      _ = p*(x*y+x*z+y*z) := eqn
      _ = _ := by ring
  have pos : 0 < p*x*y := Nat.mul_pos (Nat.mul_pos prime.pos hx) hy
  have gap : (p*(x+y))*z < (4*x*y)*z := by omega
  have gt : p*(x+y) < 4*x*y := Nat.lt_of_mul_lt_mul_right gap
  let N := 4*x*y - p*(x+y)
  have hN : 0 < N := Nat.sub_pos_of_lt gt
  have lattice : 4*x*y = p*(x+y)+N := by dsimp [N]; omega
  have prod : N*z = p*x*y := by rw [lattice, Nat.add_mul] at balance; omega
  have uN : N.Coprime p := by
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro hn
    have h : p ∣ 4*x*y := lattice ▸ dvd_add (Nat.dvd_mul_right p _) hn
    rcases prime.dvd_mul.mp h with h | h
    · rcases prime.dvd_mul.mp h with h | h
      · exact (prime.coprime_iff_not_dvd.mp oddUnit.symm) h
      · exact hxUnit h
    · exact hyUnit h
  obtain ⟨Q, R, _, _, q, r, fac⟩ :=
    hitFromCoordinates prime.pos (by decide : 0 < 4) hx hy lattice
  have f : (4*1)*x = Q+p := by simpa using q
  have g : (4*1)*y = R+p := by simpa using r
  have pair : Q*R = p^2+(4*1)*N := by simpa using fac
  have integral : N ∣ p*1*x*y := ⟨z, by simpa using prod.symm⟩
  have budget := (oneCoordinateIff (by decide : 0 < 1) uN pair f g).mp integral
  have vx : quarterCoordinate p Q = x := by simpa using scaledQuarter f
  have vy : quarterCoordinate p R = y := by simpa using scaledQuarter g
  refine ⟨N, Q, R, hN, uN, fac, ⟨x, q.symm⟩, by simpa [vx] using budget,
    vx.symm, vy.symm, ?_⟩
  rw [← prod, Nat.mul_div_cancel_left _ hN]

set_option maxRecDepth 4096 in
/-- Here every divisor misses the full congruence, while the weaker square
test succeeds at the same norm and supplies all three denominators. -/
theorem projectedSquareStrictGain :
    Nat.Prime 1129 ∧ 1129 % 840 = 289 ∧ (1277541 = 1129^2+4*725) ∧
      jacobiSym 725 1129 = -1 ∧ jacobiSym 31 1129 = -1 ∧
      (∀ Q : ℕ, Q ∣ 1277541 → ¬(4*725 ∣ Q+1129)) ∧
      31*41211 = 1277541 ∧ 31+1129 = 4*290 ∧ ¬725 ∣ 290 ∧ 725 ∣ 290^2 ∧
      Decomposition 1129 290 10585 4780186 := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, ?_,
    by decide, by decide, by decide, by decide,
    by unfold Decomposition; decide⟩
  intro Q h
  obtain ⟨a, x, ha, hx, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show Q ∣ 9*(19*(31*241)) from h)
  obtain ⟨b, y, hb, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hy
  have atable : ∀ i : Fin 10, i.val ∣ 9 → i.val = 1 ∨ i.val = 3 ∨ i.val = 9 := by decide
  have av := atable ⟨a, by have := Nat.le_of_dvd (by decide : 0 < 9) ha; omega⟩ ha
  have bv := (Nat.dvd_prime (by decide : Nat.Prime 19)).mp hb
  have cv := (Nat.dvd_prime (by decide : Nat.Prime 31)).mp hc
  have dv := (Nat.dvd_prime (by decide : Nat.Prime 241)).mp hd
  rcases av with rfl | rfl | rfl <;> rcases bv with rfl | rfl <;>
    rcases cv with rfl | rfl <;> rcases dv with rfl | rfl <;> decide

end ErdosStraus.Norm
