import BoundedShift
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq

/-! # A divisor of a fixed quarter coordinate

Both choices d = 1 and d = p use 4N = d² + pt. Every successful pair
can be chosen with squarefree unused factor W and distinct residues for
the divisors of W. Composite positive shifts are allowed.
-/

namespace ErdosStraus.DualTable

open ErdosStraus.Universal ErdosStraus.SignedRatios ErdosStraus.Upstream

/-- The shift is coprime to every actual factor of the coordinate. -/
theorem tableUnit {p t d N : ℕ} (unit : t.Coprime d) (table : 4*N = d^2+p*t) :
    t.Coprime (4*N) := by
  rw [table, Nat.coprime_add_mul_right_right]
  exact unit.pow_right 2

/-- For a given factorization the quadratic congruence is exactly the
additive divisibility test, even if the shift is composite. -/
theorem rootIffSum {p t d W a b : ℕ} (unit : t.Coprime d)
    (table : 4*(W*a*b) = d^2+p*t) :
    t ∣ 4*W*a^2+d^2 ↔ t ∣ a+b := by
  have cancel := (tableUnit unit table).of_dvd_right
    (show 4*W*a ∣ 4*(W*a*b) from ⟨b, by ring⟩)
  have identity : 4*W*a^2+d^2+p*t = 4*W*a*(a+b) := by
    rw [Nat.add_assoc, ← table]
    ring
  rw [Nat.dvd_add_iff_left (Nat.dvd_mul_left t p), identity]
  exact ⟨cancel.dvd_of_dvd_mul_left, fun h => h.trans (Nat.dvd_mul_left _ _)⟩

/-- The complementary divisor hits the same root condition. -/
theorem complementaryRoot {p t d W a b : ℕ} (unit : t.Coprime d)
    (table : 4*(W*a*b) = d^2+p*t) :
    t ∣ 4*W*a^2+d^2 ↔ t ∣ 4*W*b^2+d^2 := by
  have flipped : 4*(W*b*a) = d^2+p*t := by rw [← table]; ring
  rw [rootIffSum unit table, rootIffSum unit flipped, Nat.add_comm a]

/-- A cofactor is admissible if the other two factors add to a multiple
of the shift. The factors may have common prime divisors. -/
def Admissible (t N W : ℕ) : Prop :=
  ∃ a b : ℕ, N = W*a*b ∧ t ∣ a+b

/-- Minimality excludes every nontrivial equal-residue pair whose product
can be paid for by the unused factor. -/
theorem noNeutralPair {t N W u v : ℕ} (hN : 0 < N) (good : Admissible t N W)
    (least : ∀ V, Admissible t N V → W ≤ V)
    (budget : u*v ∣ W) (same : u ≡ v [MOD t]) : u*v = 1 := by
  obtain ⟨a, b, split, hit⟩ := good
  obtain ⟨V, fac⟩ := budget
  have moved : N = V*(a*u)*(b*v) := by rw [split, fac]; ring
  have newHit : t ∣ a*u+b*v := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((same.mul_left a).add_right (b*v)).trans
    rw [← Nat.add_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (hit.trans (Nat.dvd_mul_right _ _))
  have bound := least V ⟨_, _, moved, newHit⟩
  have positive : 0 < W := Nat.pos_of_mul_pos_right
    (Nat.pos_of_mul_pos_right (show 0 < W*a*b by rwa [← split]))
  rw [fac] at positive bound
  have upper : u*v ≤ 1 := Nat.le_of_mul_le_mul_right
    (by rwa [Nat.one_mul]) (Nat.pos_of_mul_pos_left positive)
  have lower := Nat.pos_of_mul_pos_right positive
  omega

/-- The least unused factor is squarefree. -/
theorem minimalSquarefree {t N W : ℕ} (hN : 0 < N) (good : Admissible t N W)
    (least : ∀ V, Admissible t N V → W ≤ V) : Squarefree W := by
  intro j hj
  exact Nat.isUnit_iff.mpr (Nat.eq_one_of_mul_eq_one_right
    (noNeutralPair hN good least hj (Nat.ModEq.refl j)))

/-- Two distinct divisors of the least unused factor cannot coincide
modulo the shift. Cancelling their gcd recovers a valid product budget. -/
theorem minimalInjective {t N W : ℕ} (hN : 0 < N) (unit : t.Coprime N)
    (good : Admissible t N W) (least : ∀ V, Admissible t N V → W ≤ V)
    {c e : ℕ} (hc : c ∣ W) (he : e ∣ W) (same : c ≡ e [MOD t]) : c = e := by
  obtain ⟨a, b, split, hit⟩ := good
  have wN : W ∣ N := ⟨a*b, by rw [split, Nat.mul_assoc]⟩
  have tg := unit.of_dvd_right (((Nat.gcd_dvd_left c e).trans hc).trans wN)
  obtain ⟨u, v, cop, cu, ev⟩ := Nat.exists_coprime c e
  have budget := cop.mul_dvd_of_dvd_of_dvd
    ((show u ∣ c from ⟨_, cu⟩).trans hc) ((show v ∣ e from ⟨_, ev⟩).trans he)
  have residue : u ≡ v [MOD t] := Nat.ModEq.cancel_right_of_coprime tg
    (by rw [← cu, ← ev]; exact same)
  have both := noNeutralPair hN ⟨_, _, split, hit⟩ least budget residue
  have one := Nat.eq_one_of_mul_eq_one_right both
  have other := Nat.eq_one_of_mul_eq_one_left both
  rw [one] at cu
  rw [other] at ev
  exact cu.trans ev.symm

/-- A normalized witness on this one coordinate, retaining the smaller
of the two complementary factors. -/
def Root (t d N : ℕ) : Prop :=
  ∃ W a b : ℕ, N = W*a*b ∧ a ≤ b ∧ Squarefree W ∧
    (∀ c e : ℕ, c ∣ W → e ∣ W → c ≡ e [MOD t] → c = e) ∧ t ∣ 4*W*a^2+d^2

/-- The normalized quadratic test and the full pair test are equivalent
on each individual coordinate. -/
theorem hitIffRoot {p t d N : ℕ} (hN : 0 < N) (unit : t.Coprime d)
    (table : 4*N = d^2+p*t) : Hit t N ↔ Root t d N := by
  classical
  constructor
  · rintro ⟨a, b, ⟨w, split⟩, hit⟩
    have available : ∃ W, Admissible t N W :=
      ⟨w, a, b, by rw [split]; ring, hit⟩
    let W := Nat.find available
    have good : Admissible t N W := Nat.find_spec available
    have least : ∀ V, Admissible t N V → W ≤ V := fun _ h => Nat.find_min' available h
    have sq := minimalSquarefree hN good least
    have cop := (Nat.coprime_mul_iff_right.mp (tableUnit unit table)).2
    have inj := fun c e => @minimalInjective t N W hN cop good least c e
    obtain ⟨u, v, fac, sum⟩ := good
    obtain ⟨j, k, orient, order, success⟩ :
        ∃ j k : ℕ, N = W*j*k ∧ j ≤ k ∧ t ∣ j+k := by
      rcases le_total u v with h | h
      · exact ⟨u, v, fac, h, sum⟩
      · exact ⟨v, u, by rw [fac]; ring, h, by rwa [Nat.add_comm]⟩
    refine ⟨W, j, k, orient, order, sq, inj, ?_⟩
    rw [orient] at table
    exact (rootIffSum unit table).mpr success
  · rintro ⟨W, a, b, fac, _, _, _, hit⟩
    rw [fac] at table
    exact ⟨a, b, ⟨W, by rw [fac]; ring⟩, (rootIffSum unit table).mp hit⟩

private theorem balance {p t d N A y z : ℕ} (hp : 0 < p) (hN : 0 < N)
    (table : 4*N = d^2+p*t) (first : d^2*A = p*N) :
    4*A*y*z = p*(A*y+A*z+y*z) ↔ t*y*z = N*(y+z) := by
  have hA := Nat.pos_of_mul_pos_left (show 0 < d^2*A by rw [first]; exact Nat.mul_pos hp hN)
  have left : N*(4*A*y*z) = p*N*(y*z)+p*A*(t*y*z) := by
    calc
      _ = (4*N)*A*(y*z) := by ring
      _ = (d^2*A)*(y*z)+p*A*(t*y*z) := by rw [table]; ring
      _ = _ := by rw [first]
  have right : N*(p*(A*y+A*z+y*z)) = p*N*(y*z)+p*A*(N*(y+z)) := by ring
  rw [← Nat.mul_right_inj hN.ne', left, right, Nat.add_right_inj,
    Nat.mul_right_inj (Nat.mul_pos hp hA).ne']

/-- Writing j = (a+b)/t, the three denominators are pN/d², Wbj and Waj.
This identity also applies to nonminimal W. -/
theorem recover {p t d N W a b : ℕ} (hp : 0 < p) (hN : 0 < N)
    (unit : t.Coprime d) (table : 4*N = d^2+p*t) (integral : d^2 ∣ p*N)
    (split : N = W*a*b) (root : t ∣ 4*W*a^2+d^2) :
    Decomposition p (p*N/d^2) (W*b*((a+b)/t)) (W*a*((a+b)/t)) := by
  have full := table
  rw [split] at full
  have hit := (rootIffSum unit full).mp root
  let j := (a+b)/t
  have sum : t*j = a+b := Nat.mul_div_cancel' hit
  have first := Nat.mul_div_cancel' integral
  have hA := Nat.pos_of_mul_pos_left (show 0 < d^2*(p*N/d^2) by
    rw [first]; exact Nat.mul_pos hp hN)
  have parts : 0 < W*a*b := by rwa [← split]
  have wa := Nat.pos_of_mul_pos_right parts
  have wb := Nat.mul_pos (Nat.pos_of_mul_pos_right wa) (Nat.pos_of_mul_pos_left parts)
  have ha := Nat.pos_of_mul_pos_left wa
  have hj := Nat.pos_of_mul_pos_left (show 0 < t*j by rw [sum]; omega)
  refine ⟨hA, Nat.mul_pos wb hj, Nat.mul_pos wa hj, (balance hp hN table first).mpr ?_⟩
  change t*(W*b*j)*(W*a*j) = N*(W*b*j+W*a*j)
  calc
    _ = W*a*b*(W*j*(t*j)) := by ring
    _ = _ := by rw [sum, split]; ring

/-- This is a necessary and sufficient condition for all completions of
the specified denominator, including both choices of the table. -/
theorem rootIffCompletion {p t d N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (unit : t.Coprime d) (table : 4*N = d^2+p*t) (integral : d^2 ∣ p*N) :
    Root t d N ↔ ∃ y z, Decomposition p (p*N/d^2) y z := by
  constructor
  · rintro ⟨_, _, _, split, _, _, _, root⟩
    exact ⟨_, _, recover hp hN unit table integral split root⟩
  · rintro ⟨y, z, _, hy, _, eqn⟩
    have cop := (Nat.coprime_mul_iff_right.mp (tableUnit unit table)).2
    have reduced := (balance hp hN table (Nat.mul_div_cancel' integral)).mp eqn
    exact (hitIffRoot hN unit table).mp (hitOfFraction hy cop reduced)

/-- For a prime one modulo four, d = 1 or d = p always makes the
prescribed first denominator integral. -/
theorem firstIntegral {p d t N : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (choice : d = 1 ∨ d = p) (table : 4*N = d^2+p*t) : d^2 ∣ p*N := by
  rcases choice with hd | hd
  · simp [hd]
  · subst d
    have := hp.two_le
    have cop : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 4) h
      omega
    have divides : p ∣ 4*N := ⟨p+t, by rw [table]; ring⟩
    rw [pow_two]
    exact Nat.mul_dvd_mul_left p (cop.dvd_of_dvd_mul_left divides)

/-- The full ordered conjecture is equivalent to a normalized divisor
hit on either table with 0 < t < p. A smaller bound on t requires its
own arithmetic argument. -/
theorem upstreamIffTables :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
      ∀ p : ℕ, p.Prime → p % 4 = 1 →
        ∃ d t N : ℕ, (d = 1 ∨ d = p) ∧ 0 < t ∧ t < p ∧ t % 4 = 3 ∧
          4*N = d^2+p*t ∧ Root t d N := by
  constructor
  · intro all p hp r
    obtain ⟨x, q, pos, small, step, hit⟩ := BoundedShift.upstreamIffHits.mp all p hp r
    have tab : 4*(p*x) = p^2+p*q := by
      calc
        _ = p*(4*x) := by ring
        _ = _ := by rw [step]; ring
    have hN := Nat.mul_pos hp.pos (show 0 < x by omega)
    have unit := (Nat.coprime_mul_iff_right.mp (BoundedShift.shiftUnit hp r step small)).1
    exact ⟨p, q, p*x, Or.inr rfl, pos, small, by omega, tab, (hitIffRoot hN unit tab).mp hit⟩
  · intro tables
    apply orderedTargetIffPrimeBranch.mpr
    intro p hp r
    obtain ⟨d, t, N, choice, pos, small, _, tab, root⟩ := tables p hp r
    have unit : t.Coprime d := by
      rcases choice with rfl | hd
      · simp
      rw [hd]
      exact (hp.coprime_iff_not_dvd.mpr fun h => small.not_ge (Nat.le_of_dvd pos h)).symm
    have hN : 0 < N := by
      have := Nat.mul_pos hp.pos pos
      omega
    obtain ⟨y, z, dec⟩ :=
      (rootIffCompletion hp.pos hN unit tab (firstIntegral hp r choice tab)).mp root
    exact ⟨_, y, z, dec⟩

/-- On the fixed coordinate, the affine congruence just asks for the
negative of N modulo t. -/
theorem affineIffSum {p t d N E : ℕ} (unit : t.Coprime d)
    (table : 4*N = d^2+p*t) : t ∣ 4*E+d^2 ↔ t ∣ E+N := by
  have four := (Nat.coprime_mul_iff_right.mp (tableUnit unit table)).1
  have identity : 4*E+d^2+p*t = 4*(E+N) := by
    rw [Nat.add_assoc, ← table, Nat.mul_add]
  rw [Nat.dvd_add_iff_left (Nat.dvd_mul_left t p), identity]
  exact ⟨four.dvd_of_dvd_mul_left, fun h => h.trans (Nat.dvd_mul_left _ _)⟩

/-- The complementary divisor F = N²/E supplies the second denominator.
Both quotients are exact, including for composite t. -/
theorem squareDivisorPair {t N E : ℕ} (hN : 0 < N) (unit : t.Coprime N)
    (factor : E ∣ N^2) (hit : t ∣ E+N) :
    let y := (E+N)/t
    let z := (N^2/E+N)/t
    0 < y ∧ 0 < z ∧ t*y*z = N*(y+z) := by
  let F := N^2/E
  have product : E*F = N^2 := Nat.mul_div_cancel' factor
  have other : t ∣ F+N := by
    apply ((unit.pow_right 2).of_dvd_right factor).dvd_of_dvd_mul_left
    rw [Nat.mul_add, product, show N^2+E*N = (E+N)*N by ring]
    exact hit.trans (Nat.dvd_mul_right _ _)
  let y := (E+N)/t
  let z := (F+N)/t
  have ty : t*y = E+N := Nat.mul_div_cancel' hit
  have tz : t*z = F+N := Nat.mul_div_cancel' other
  have hty : 0 < t*y := by rw [ty]; positivity
  have htz : 0 < t*z := by rw [tz]; positivity
  refine ⟨Nat.pos_of_mul_pos_left hty, Nat.pos_of_mul_pos_left htz, ?_⟩
  change t*y*z = N*(y+z)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hty)
  calc
    _ = (t*y)*(t*z) := by ring
    _ = E*F + E*N + F*N + N^2 := by rw [ty, tz]; ring
    _ = N*(t*y+t*z) := by rw [ty, tz, product]; ring
    _ = _ := by ring

/-- Direct reconstruction from one divisor, with no minimality or order
condition on that divisor. -/
theorem squareDivisorRecover {p t d N E : ℕ} (hp : 0 < p) (hN : 0 < N)
    (unit : t.Coprime d) (table : 4*N = d^2+p*t) (integral : d^2 ∣ p*N)
    (factor : E ∣ N^2) (hit : t ∣ 4*E+d^2) :
    Decomposition p (p*N/d^2) ((E+N)/t) ((N^2/E+N)/t) := by
  have cop := (Nat.coprime_mul_iff_right.mp (tableUnit unit table)).2
  obtain ⟨hy, hz, eqn⟩ := squareDivisorPair hN cop factor ((affineIffSum unit table).mp hit)
  have first := Nat.mul_div_cancel' integral
  have hA := Nat.pos_of_mul_pos_left (show 0 < d^2*(p*N/d^2) by
    rw [first]; exact Nat.mul_pos hp hN)
  exact ⟨hA, hy, hz, (balance hp hN table first).mpr eqn⟩

/-- A single divisor in the lower half of the complementary pairs
is equivalent to the full normalized witness on the same coordinate. -/
theorem squareDivisorIffRoot {p t d N : ℕ} (hN : 0 < N) (unit : t.Coprime d)
    (table : 4*N = d^2+p*t) :
    (∃ E : ℕ, E ∣ N^2 ∧ E ≤ N ∧ t ∣ 4*E+d^2) ↔ Root t d N := by
  constructor
  · rintro ⟨E, factor, _, hit⟩
    have cop := (Nat.coprime_mul_iff_right.mp (tableUnit unit table)).2
    obtain ⟨hy, _, eqn⟩ := squareDivisorPair hN cop factor ((affineIffSum unit table).mp hit)
    exact (hitIffRoot hN unit table).mp (hitOfFraction hy cop eqn)
  · rintro ⟨W, a, b, split, order, _, _, hit⟩
    refine ⟨W*a^2, ⟨W*b^2, by rw [split]; ring⟩, ?_, ?_⟩
    · rw [split, pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left (W*a) order
    · simpa only [Nat.mul_assoc] using hit

/-- The full ordered conjecture is equivalent to one square-divisor hit
for every prime one modulo four. No primality assumption is made on t. -/
theorem upstreamIffSquareDivisor :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
      ∀ p : ℕ, p.Prime → p % 4 = 1 →
        ∃ d t N E : ℕ, (d = 1 ∨ d = p) ∧ 0 < t ∧ t < p ∧ t % 4 = 3 ∧
          4*N = d^2+p*t ∧ E ∣ N^2 ∧ E ≤ N ∧ t ∣ 4*E+d^2 := by
  rw [upstreamIffTables]
  have translate {p d t N : ℕ} (hp : p.Prime) (choice : d = 1 ∨ d = p)
      (pos : 0 < t) (small : t < p) (table : 4*N = d^2+p*t) :
      (∃ E : ℕ, E ∣ N^2 ∧ E ≤ N ∧ t ∣ 4*E+d^2) ↔ Root t d N := by
    have unit : t.Coprime d := by
      rcases choice with rfl | hd
      · simp
      rw [hd]
      exact (hp.coprime_iff_not_dvd.mpr fun h => small.not_ge (Nat.le_of_dvd pos h)).symm
    have hN : 0 < N := by
      have := Nat.mul_pos hp.pos pos
      omega
    exact squareDivisorIffRoot hN unit table
  constructor
  · intro tables p hp r
    obtain ⟨d, t, N, choice, pos, small, res, tab, root⟩ := tables p hp r
    obtain ⟨E, factor, le, hit⟩ := (translate hp choice pos small tab).mpr root
    exact ⟨d, t, N, E, choice, pos, small, res, tab, factor, le, hit⟩
  · intro divisors p hp r
    obtain ⟨d, t, N, E, choice, pos, small, res, tab, hit⟩ := divisors p hp r
    exact ⟨d, t, N, choice, pos, small, res, tab,
      (translate hp choice pos small tab).mp ⟨E, hit⟩⟩

end ErdosStraus.DualTable
