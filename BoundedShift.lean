import SignedRatios
import UpstreamTarget

/-! # A bounded divisor-pair statement equivalent to Erdős problem 242

The least denominator of a strict decomposition of a prime one modulo four
lies strictly between one quarter and one half of that prime. This lets the
shift range over positive integers below the prime, with no sieve hypotheses.
-/

namespace ErdosStraus.BoundedShift

open ErdosStraus.Universal ErdosStraus.Upstream ErdosStraus.SignedRatios

private theorem primeUnit {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (lt : a < p) :
    p.Coprime a :=
  hp.coprime_iff_not_dvd.mpr fun h => lt.not_ge (Nat.le_of_dvd ha h)

private theorem unitFour {p : ℕ} (hp : p.Prime) (r : p % 4 = 1) :
    p.Coprime 4 := by
  have := hp.two_le
  exact primeUnit hp (by decide) (by omega)

/-- When both smaller denominators are below the prime, the positive
defect in the two-term equation divides their sum. -/
theorem defectDividesSum {p x y z : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (hxy : x < y) (hyp : y < p) (dec : Decomposition p x y z) :
    ∃ N : ℕ, 0 < N ∧ 4*x*y = p*(x+y)+N ∧ N ∣ x*y ∧ N ∣ x+y := by
  obtain ⟨hx, hy, hz, eqn⟩ := dec
  have balance : 4*x*y*z = p*(x+y)*z + p*(x*y) := by rw [eqn]; ring
  have pos := Nat.mul_pos hp.pos (Nat.mul_pos hx hy)
  have gt : p*(x+y) < 4*x*y := by
    apply Nat.lt_of_mul_lt_mul_right (a := z)
    omega
  let N := 4*x*y - p*(x+y)
  have hN : 0 < N := Nat.sub_pos_of_lt gt
  have add : 4*x*y = p*(x+y)+N := by dsimp [N]; omega
  have reduced : N*z = p*(x*y) := by rw [add, Nat.add_mul] at balance; omega
  have unit : N.Coprime p := by
    have allFactors := ((unitFour hp r).mul_right
      (primeUnit hp hx (hxy.trans hyp))).mul_right (primeUnit hp hy hyp)
    rw [add, Nat.coprime_mul_left_add_right] at allFactors
    exact allFactors.symm
  have divides : N ∣ x*y := unit.dvd_of_dvd_mul_left ⟨z, reduced.symm⟩
  refine ⟨N, hN, add, divides, unit.dvd_of_dvd_mul_left ?_⟩
  apply (Nat.dvd_add_iff_left (dvd_refl N)).mpr
  rw [← add, Nat.mul_assoc]
  exact divides.trans (Nat.dvd_mul_left _ _)

/-- The least denominator of every strictly ordered decomposition on the
prime branch satisfies p/4 < x < p/2, with strict integer inequalities. -/
theorem leastBounds {p x y z : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (hxy : x < y) (hyz : y < z) (dec : Decomposition p x y z) :
    p < 4*x ∧ 2*x < p := by
  have hx := dec.1
  have hy := dec.2.1
  have hz := dec.2.2.1
  have balance : 4*x*(y*z) = p*(y*z) + x*(p*(y+z)) := by
    rw [← Nat.mul_assoc, dec.2.2.2]
    ring
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := y*z)
    rw [balance]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hx (Nat.mul_pos hp.pos (by omega)))
  by_cases hyp : y < p
  · obtain ⟨N, _, add, _, divides⟩ := defectDividesSum hp r hxy hyp dec
    have small := Nat.le_of_dvd (show 0 < x+y by omega) divides
    have strict : 2*x*(x+y) < 4*x*y := by
      calc
        _ < 2*x*(y+y) := (Nat.mul_lt_mul_left (by omega : 0 < 2*x)).mpr (by omega)
        _ = _ := by ring
    have lt : 2*x < p+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := x+y)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  · have rough : p*(y+z) ≤ 2*(y*z) := by
      calc
        _ = p*y + p*z := Nat.mul_add _ _ _
        _ ≤ z*y + y*z := Nat.add_le_add (Nat.mul_le_mul_right y (by omega))
          (Nat.mul_le_mul_right z (by omega))
        _ = _ := by ring
    have bound : 4*x ≤ p + 2*x := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hz)
      calc
        _ = p*(y*z) + x*(p*(y+z)) := balance
        _ ≤ p*(y*z) + x*(2*(y*z)) := Nat.add_le_add_left (Nat.mul_le_mul_left x rough) _
        _ = _ := by ring
    omega

private theorem twicePrime {p a : ℕ} (lt : p < a) (divides : p ∣ a) : 2*p ≤ a := by
  obtain ⟨k, rfl⟩ := divides
  have hk := Nat.lt_of_mul_lt_mul_left (show p*1 < p*k by simpa using lt)
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left p hk

private theorem largeLast {p x y z : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (hx : x < p) (hyp : p ≤ y) (hyz : y < z) (dec : Decomposition p x y z) :
    2*p ≤ z := by
  have unit := primeUnit hp dec.1 hx
  have yz : p ∣ y*z := by
    apply ((unitFour hp r).mul_right unit).dvd_of_dvd_mul_left
    rw [← Nat.mul_assoc, dec.2.2.2]
    exact Nat.dvd_mul_right _ _
  rcases hp.dvd_mul.mp yz with py | pz
  · rcases hyp.eq_or_lt with rfl | lt
    · have balance : 3*x*z = p*(x+z) := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        have eqn := dec.2.2.2
        grind
      have := hp.two_le
      have three := primeUnit hp (by decide : 0 < 3) (by omega)
      exact twicePrime hyz ((three.mul_right unit).dvd_of_dvd_mul_left ⟨_, balance⟩)
    · exact (twicePrime lt py).trans hyz.le
  · exact twicePrime (hyp.trans_lt hyz) pz

/-- A square-root gap below the half-prime bound. The difference
4xy - p(x+y) divides x+y with quotient three modulo four when y < p. -/
theorem leastGap {p x y z : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (hxy : x < y) (hyz : y < z) (dec : Decomposition p x y z) :
    2*(p+1) ≤ 3*(p-2*x+1)^2 := by
  obtain ⟨lo, hi⟩ := leastBounds hp r hxy hyz dec
  have hx := dec.1
  have hy := dec.2.1
  have hz := dec.2.2.1
  let t := p-2*x
  have pt : p = t + 2*x := by dsimp [t]; omega
  change 2*(p+1) ≤ 3*(t+1)^2
  by_cases hyp : y < p
  · obtain ⟨N, pos, add, ⟨m, prod⟩, ⟨h, sum⟩⟩ := defectDividesSum hp r hxy hyp dec
    have scalar : 4*m = p*h+1 := by
      apply Nat.eq_of_mul_eq_mul_left pos
      calc
        _ = 4*(N*m) := by ring
        _ = p*(N*h)+N := by rw [← prod, ← sum, ← add, Nat.mul_assoc 4]
        _ = _ := by ring
    have hr : (p*h+1) % 4 = 0 := by rw [← scalar]; omega
    rw [Nat.add_mod, Nat.mul_mod, r] at hr
    have third : 3*N ≤ x+y := by
      rw [sum, Nat.mul_comm 3]
      exact Nat.mul_le_mul_left N (by omega)
    have above : p < x+y := by
      apply Nat.lt_of_mul_lt_mul_right (a := x+y)
      obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hxy.le
      have square : (x+y)*(x+y) = 4*x*y+g^2 := by rw [hg]; ring
      omega
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 3*p+1 ≤ 12*x by omega)
    have compare : c*(p+1) ≤ c*(x+y) := Nat.mul_le_mul_left c above
    have identity : c*(x+y) + x+y = 12*x*x + 3*N := by
      have ext := congrArg (fun a => a*(x+y)) hc
      grind
    have target : c*(p+1) + 3*(t+1)^2 = 12*x*x + 2*(p+1) := by
      have ext := congrArg (fun a => a*(p+1)) hc
      rw [pt] at ext ⊢
      grind
    omega
  · have last := largeLast hp r (by omega) (by omega) hyz dec
    have small : 5*x ≤ 2*p := by
      have py := Nat.mul_le_mul_left x (Nat.mul_le_mul_right z (show p ≤ y by omega))
      have pz := Nat.mul_le_mul_left x (Nat.mul_le_mul_left y last)
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hz)
      have eqn := dec.2.2.2
      grind
    have ht : 0 < t := by omega
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ht
    have square : 3*(t+1)^2 = 10*t+2 + (3*w^2+2*w) := by rw [hw]; ring
    omega

/-- Coprimality follows from the shift equation and its range. -/
theorem shiftUnit {p x q : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (step : 4*x = p+q) (small : q < p) : q.Coprime (p*x) := by
  have qpos : 0 < q := by omega
  have qp := (primeUnit hp qpos small).symm
  have allFactors : q.Coprime (4*x) := by
    rw [step, Nat.coprime_add_self_right]
    exact qp
  exact qp.mul_right (Nat.coprime_mul_iff_right.mp allFactors).2

/-- A divisor pair for a positive shift strictly below p. -/
def HasHit (p : ℕ) : Prop :=
  ∃ x q : ℕ, 0 < q ∧ q < p ∧ 4*x = p+q ∧ Hit q (p*x)

/-- The bound on the shift loses no solutions on the prime branch. -/
theorem orderedIffHit {p : ℕ} (hp : p.Prime) (r : p % 4 = 1) :
    OrderedTarget p ↔ HasHit p := by
  rw [← strictIffOrderedTarget hp.pos]
  constructor
  · rintro ⟨x, y, z, hxy, hyz, dec⟩
    obtain ⟨lo, hi⟩ := leastBounds hp r hxy hyz dec
    let q := 4*x-p
    have qpos : 0 < q := Nat.sub_pos_of_lt lo
    have step : 4*x = p+q := by dsimp [q]; omega
    have small : q < p := by omega
    have : NeZero q := ⟨qpos.ne'⟩
    refine ⟨x, q, qpos, small, step, ?_⟩
    rw [← oddRatiosIffHit q (p*x) 0, oddRatiosIffCompletion hp.pos step (shiftUnit hp r step small)]
    exact ⟨y, z, dec⟩
  · rintro ⟨x, q, _, _, step, hit⟩
    obtain ⟨_, _, dec⟩ := fromHit hp.pos step dvd_rfl hit
    exact ErdosStraus.Order.strictOfPrimeDivisors r hp.eq_one_or_self_of_dvd dec

/-- The full ordered conjecture is equivalent to a single bounded-shift
statement with no auxiliary distribution assumptions. -/
theorem upstreamIffHits :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
      (∀ p : ℕ, p.Prime → p % 4 = 1 → HasHit p) := by
  constructor
  · intro all p hp r
    have := hp.two_le
    exact (orderedIffHit hp r).mp (all p (by omega))
  · intro hits
    apply orderedTargetIffPrimeBranch.mpr
    intro p hp r
    obtain ⟨x, q, _, _, step, hit⟩ := hits p hp r
    obtain ⟨y, z, dec⟩ := fromHit hp.pos step dvd_rfl hit
    exact ⟨x, y, z, dec⟩

private theorem cancelPrime {p q x a b k : ℕ} (step : 4*x = p+q)
    (unit : q.Coprime x) (split : x = a*b*k) :
    q ∣ p*a+b ↔ q ∣ 4*a^2*k+1 := by
  have qb := unit.of_dvd_right (show b ∣ x by
    rw [split]
    exact (Nat.dvd_mul_left b a).trans (Nat.dvd_mul_right _ _))
  have identity : p*a+b+q*a = b*(4*a^2*k+1) := by
    calc
      _ = (p+q)*a + b := by ring
      _ = _ := by rw [← step, split]; ring
  rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right q a), identity]
  exact ⟨qb.dvd_of_dvd_mul_left, fun h => h.trans (Nat.dvd_mul_left _ _)⟩

/-- Move the prime out of the factor budget. Both congruences now use
only the three factors of x, and all possible completions are retained. -/
theorem hitIffSplit {p x q : ℕ} (hp : p.Prime) (step : 4*x = p+q)
    (unit : q.Coprime x) :
    Hit q (p*x) ↔
      ∃ a b k : ℕ, x = a*b*k ∧ (q ∣ a+b ∨ q ∣ 4*a^2*k+1) := by
  constructor
  · rintro ⟨u, v, budget, sum⟩
    by_cases used : p ∣ u*v
    · have orient : ∃ a b : ℕ, (p*a)*b ∣ p*x ∧ q ∣ p*a+b := by
        rcases hp.dvd_mul.mp used with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨a, v, budget, sum⟩
        · exact ⟨a, u, by rwa [Nat.mul_comm (p*a)], by rwa [Nat.add_comm]⟩
      obtain ⟨a, b, factors, hit⟩ := orient
      rw [Nat.mul_assoc] at factors
      obtain ⟨k, split⟩ := Nat.dvd_of_mul_dvd_mul_left hp.pos factors
      exact ⟨a, b, k, split, Or.inr ((cancelPrime step unit split).mp hit)⟩
    · obtain ⟨k, split⟩ := (hp.coprime_iff_not_dvd.mpr used).symm.dvd_of_dvd_mul_left budget
      exact ⟨u, v, k, split, Or.inl sum⟩
  · rintro ⟨a, b, k, split, first | second⟩
    · exact ⟨a, b, (show a*b ∣ x from ⟨k, split⟩).trans (Nat.dvd_mul_left x p), first⟩
    · exact ⟨p*a, b, ⟨k, by rw [split]; ring⟩, (cancelPrime step unit split).mpr second⟩

/-- Cancelling the common factor of the two chosen parts moves its square
to the unused part. This preserves the quarter coordinate and the hit. -/
theorem primitiveSplit {q x a b k : ℕ} (unit : q.Coprime x)
    (split : x = a*b*k) (either : q ∣ a+b ∨ q ∣ 4*a^2*k+1) :
    ∃ u v w : ℕ, u.Coprime v ∧ x = u*v*w ∧ (q ∣ u+v ∨ q ∣ 4*u^2*w+1) := by
  obtain ⟨u, v, cop, ha, hb⟩ := Nat.exists_coprime a b
  let g := Nat.gcd a b
  have perm : x = u*v*(g^2*k) := by
    unfold g
    calc
      _ = a*b*k := split
      _ = (u*Nat.gcd a b)*(v*Nat.gcd a b)*k := congrArg (· * k) (congrArg₂ (· * ·) ha hb)
      _ = _ := by ring
  refine ⟨u, v, g^2*k, cop, perm, ?_⟩
  rcases either with h | h
  · have ug := unit.of_dvd_right (show g ∣ x by
      rw [split]
      exact ((Nat.gcd_dvd_left a b).trans (Nat.dvd_mul_right _ b)).trans (Nat.dvd_mul_right _ k))
    left
    apply ug.dvd_of_dvd_mul_right
    rwa [Nat.add_mul, ← ha, ← hb]
  · right
    have eq : 4*u^2*(g^2*k)+1 = 4*a^2*k+1 := by
      calc
        _ = 4*(u*g)^2*k+1 := by ring
        _ = _ := by rw [← ha]
    rwa [eq]

/-- The additive branch has a shorter shift range. -/
theorem sumBound {p q a b k : ℕ} (pos : 0 < q) (step : 4*(a*b*k) = p+q)
    (hit : q ∣ a+b) : 3*q ≤ p+4 := by
  have total : 0 < a*b*k := by omega
  have prod := Nat.pos_of_mul_pos_right total
  have ha := Nat.pos_of_mul_pos_right prod
  have hb := Nat.pos_of_mul_pos_left prod
  have sum := Nat.le_of_dvd (show 0 < a+b by omega) hit
  have bound := Nat.le_of_dvd total (Nat.dvd_mul_right (a*b) k)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have small : a+b ≤ a*b+1 := by
    rw [hi, hj, Nat.succ_mul, Nat.mul_succ]
    omega
  omega

/-- In the quadratic branch the complementary divisor is also three
modulo four, so the shift is at most one third of the tested integer. -/
theorem quadraticBound {p q a b k : ℕ} (r : p % 4 = 1) (step : 4*(a*b*k) = p+q)
    (hit : q ∣ 4*a^2*k+1) : 3*q ≤ 4*a^2*k+1 := by
  obtain ⟨j, eq⟩ := hit
  have qr : q % 4 = 3 := by omega
  have jr : (q*j) % 4 = 1 := by
    rw [← eq, Nat.mul_assoc 4]
    omega
  rw [Nat.mul_mod, qr] at jr
  rw [eq, Nat.mul_comm 3]
  exact Nat.mul_le_mul_left q (by omega)

/-- An equivalent statement about a bounded shift and a primitive
factorization of its quarter coordinate. -/
theorem upstreamIffSplits :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
      ∀ p : ℕ, p.Prime → p % 4 = 1 →
        ∃ q a b k : ℕ, 0 < q ∧ q < p ∧ 4*(a*b*k) = p+q ∧ a.Coprime b ∧
          (q ∣ a+b ∨ q ∣ 4*a^2*k+1) := by
  rw [upstreamIffHits]
  constructor
  · intro hits p hp r
    obtain ⟨x, q, pos, small, step, hit⟩ := hits p hp r
    have unit := (Nat.coprime_mul_iff_right.mp (shiftUnit hp r step small)).2
    obtain ⟨_, _, _, split, either⟩ := (hitIffSplit hp step unit).mp hit
    obtain ⟨a, b, k, cop, rfl, hit'⟩ := primitiveSplit unit split either
    exact ⟨q, a, b, k, pos, small, step, cop, hit'⟩
  · intro splits p hp r
    obtain ⟨q, a, b, k, pos, small, step, _, either⟩ := splits p hp r
    have unit := (Nat.coprime_mul_iff_right.mp (shiftUnit hp r step small)).2
    exact ⟨_, q, pos, small, step, (hitIffSplit hp step unit).mpr ⟨a, b, k, rfl, either⟩⟩

end ErdosStraus.BoundedShift
