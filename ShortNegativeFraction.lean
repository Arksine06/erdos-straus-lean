import ContinuantSign
import ContinuantTransfer

/-!
# A bounded denominator test for a negative continued fraction

The variable q is always strictly below p. In particular, when X = 1
we exchange the two ends of the determinant before choosing q. The
derivation never uses an oversized modular representative as the answer.
-/

namespace ErdosStraus.ShortNegativeFraction

open ErdosStraus.Upstream ErdosStraus.ContinuantSign

variable {p m n X q r k : ℕ}

/-- The polynomial supply in ContinuantSign, with positive entries. -/
def HasNegativeTriple (p : ℕ) : Prop :=
  ∃ m n X : ℕ, 0 < m ∧ 0 < n ∧ 0 < X ∧
    m * n * X = p + n + X ∧ jacobiSym ((m * n - 1 : ℕ) : ℤ) p = -1

/-- The first two remainders of a negative continued fraction allow a
final unit remainder. Only the smaller denominator is quantified. -/
def HasShort (p : ℕ) : Prop :=
  ∃ q : ℕ, 2 ≤ q ∧ q < p ∧ jacobiSym (q : ℤ) p = -1 ∧ q - p % q ∣ q + 1

private theorem oneMore (p : ℕ) : jacobiSym ((p + 1 : ℕ) : ℤ) p = 1 := by
  rw [← jacobiSym.one_left p]
  apply jacobiSym.mod_left'
  rw [Nat.cast_add, Nat.cast_one, show (p : ℤ) + 1 = 1 + 1 * (p : ℤ) by ring,
    Int.add_mul_emod_self_right]

private theorem ofShift (hq : 2 ≤ q) (hr : 0 < r) (small : r < q) (hk : 2 ≤ k)
    (shift : p + r = q * k) (last : r ∣ q + 1)
    (neg : jacobiSym (q : ℤ) p = -1) : HasShort p := by
  have lower := Nat.mul_le_mul_left q hk
  have repr : p = (q - r) + q * (k - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have rem : p % q = q - r := by
    rw [repr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : q - r < q)]
  exact ⟨q, hq, by omega, neg, by rw [rem, show q - (q - r) = r by omega]; exact last⟩

private theorem chosenEnd (hm : 0 < m) (hn : 0 < n) (hx : 2 ≤ X)
    (eq : m * n * X = p + n + X)
    (neg : jacobiSym ((m * n - 1 : ℕ) : ℤ) p = -1) : HasShort p := by
  let q := m * n - 1
  have prod := Nat.mul_pos hm hn
  have hq : m * n = q + 1 := by unfold q; omega
  change jacobiSym (q : ℤ) p = -1 at neg
  have q2 : 2 ≤ q := by
    by_contra! bad
    rcases (show q = 0 ∨ q = 1 by omega) with hz | ho
    · rw [hq, hz] at eq
      simp at eq
      omega
    · rw [ho, Nat.cast_one, jacobiSym.one_left] at neg
      contradiction
  have shift : p + n = q * X := by
    rw [hq, Nat.add_mul, Nat.one_mul] at eq
    omega
  by_cases one : m = 1
  · rw [one, Nat.one_mul] at hq
    have shorter : p + 1 = q * (X - 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
      omega
    have h3 : 2 ≤ X - 1 := by
      by_contra! bad
      rw [show X - 1 = 1 by omega, Nat.mul_one] at shorter
      rw [← shorter, oneMore] at neg
      contradiction
    exact ofShift q2 (by decide : 0 < 1) (by omega) h3 shorter (one_dvd _) neg
  · have lower := Nat.mul_le_mul_right n (show 2 ≤ m by omega)
    have lt : n < q := by omega
    exact ofShift q2 hn lt hx shift ⟨m, by rw [← hq, Nat.mul_comm]⟩ neg

/-- Exchange the two ends only when necessary. If both ends were 1,
the selected Jacobi symbol would be positive. -/
theorem shortOfTriple (hp : p.Prime) (hr : p % 4 = 1)
    (triple : HasNegativeTriple p) : HasShort p := by
  obtain ⟨m, n, X, hm, hn, hx, eq, neg⟩ := triple
  by_cases big : 2 ≤ X
  · exact chosenEnd hm hn big eq neg
  have n2 : 2 ≤ n := by
    by_contra! bad
    rw [show n = 1 by omega, show X = 1 by omega, Nat.mul_one, Nat.mul_one] at eq
    rw [show m * n - 1 = p + 1 by rw [show n = 1 by omega, Nat.mul_one]; omega,
      oneMore] at neg
    contradiction
  have swap : m * X * n = p + X + n := by
    rw [show m * X * n = m * n * X by ring, eq]
    omega
  apply chosenEnd hm hx n2 swap
  apply (signIff hp hr swap).mpr
  have hit := (signIff hp hr eq).mp neg
  tauto

/-- Conversely q and its first remainder determine the three entries
with no additional factorization condition. -/
theorem tripleOfShort (short : HasShort p) : HasNegativeTriple p := by
  obtain ⟨q, hq, _, neg, hdiv⟩ := short
  let n := q - p % q
  let X := p / q + 1
  have small := Nat.mod_lt p (show 0 < q by omega)
  have hn : 0 < n := by unfold n; omega
  have hx : 0 < X := Nat.succ_pos _
  obtain ⟨m, hm⟩ := hdiv
  have left : m * n = q + 1 := by unfold n; rw [Nat.mul_comm]; exact hm.symm
  have pos : 0 < m := Nat.pos_of_mul_pos_right (by rw [left]; omega : 0 < m * n)
  have shift : q * X = p + n := by
    unfold X n
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div p q
    omega
  refine ⟨m, n, X, pos, hn, hx, ?_, ?_⟩
  · rw [left, Nat.add_mul, shift, Nat.one_mul]
  · rw [left, Nat.add_sub_cancel]
    exact neg

/-- Exact equivalence between the polynomial and bounded formulations. -/
theorem tripleIffShort (hp : p.Prime) (hr : p % 4 = 1) :
    HasNegativeTriple p ↔ HasShort p :=
  ⟨shortOfTriple hp hr, tripleOfShort⟩

/-- A short negative fraction gives the ordered rational conclusion. -/
theorem orderedOfShort (hp : p.Prime) (hr : p % 4 = 1)
    (short : HasShort p) : OrderedTarget p := by
  obtain ⟨_, _, _, _, _, _, eq, neg⟩ := tripleOfShort short
  exact orderedOfSign hp hr eq neg

/-- The existence of a short negative fraction for every prime on the
branch is the unproved hypothesis in this sufficient condition. -/
theorem upstreamOfShort
    (supply : ∀ p : ℕ, p.Prime → p % 4 = 1 → HasShort p) :
    ∀ n : ℕ, 2 < n → OrderedTarget n := by
  apply upstreamOfNegativeSigns
  intro p hp hr
  obtain ⟨m, n, X, _, _, _, eq, neg⟩ := tripleOfShort (supply p hp hr)
  exact ⟨m, n, X, eq, neg⟩

variable {s c : ℕ}

/-- A variable remainder can be absorbed if it divides the next
quotient and is a quadratic residue. It need not be fixed in advance. -/
theorem ofScaledRemainder (hp : p.Prime) (hr : p % 4 = 1) (hq : 0 < q)
    (first : p + r = X * q) (second : q + s = m * r)
    (hit : s ∣ m) (unit : jacobiSym (s : ℤ) p = 1)
    (neg : jacobiSym (q : ℤ) p = -1) : OrderedTarget p := by
  obtain ⟨a, hm⟩ := hit
  have h : q + s = s * (a * r) := by rw [second, hm, mul_assoc]
  have pos : 0 < a * r := Nat.pos_of_mul_pos_left (by omega : 0 < s * (a * r))
  have reduce : q = s * (a * r - 1) := by rw [Nat.mul_sub, Nat.mul_one]; omega
  have eq : a * r * (s * X) = p + r + s * X := by
    calc
      _ = X * (s * (a * r)) := by ring
      _ = _ := by rw [← h, Nat.mul_add, first]; ring
  apply orderedOfSign hp hr eq
  rw [reduce, Nat.cast_mul, jacobiSym.mul_left, unit, one_mul] at neg
  exact neg

/-- Alternatively, a first coefficient divisible by four permits a
remainder supported by the scale times the square of the next quotient. -/
theorem ofSupportedRemainder (hp : p.Prime) (hr : p % 4 = 1) (hq : 0 < q)
    (first : p + r = 4 * c * q) (second : q + s = m * r)
    (hit : s ∣ c * m ^ 2) : OrderedTarget p := by
  have hc : 0 < c := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (by omega : 0 < 4 * c * q))
  have hm : 0 < m := Nat.pos_of_mul_pos_right (by omega : 0 < m * r)
  have h : s ∣ p * c * m ^ 2 * r := by
    rw [mul_assoc p c]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hit p) r
  obtain ⟨_, last⟩ := (ErdosStraus.ContinuantTransfer.tailTest second.symm).mpr h
  have box : 4 * c * q = 1 * r + p := by omega
  have dec := ErdosStraus.ContinuantTransfer.denominatorsOfTail (one_mul p).symm
    (by decide) hp.pos hc hq hm box second.symm last
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors hr hp.eq_one_or_self_of_dvd dec)

/-- The scale and the next remainder may jointly absorb the factor four. -/
theorem ofJointSupport (hp : p.Prime) (hr : p % 4 = 1) (hq : 0 < q) (hs : 0 < s)
    (first : p + r = X * q) (second : q + s = m * r)
    (even : 4 ∣ X * s) (support : 4 * s ∣ X * m ^ 2) : OrderedTarget p := by
  have box : X * q = 1 * r + p := by omega
  obtain ⟨_, _, _, _, _, _, dec⟩ := ErdosStraus.ContinuantTransfer.sharedFactorFour
    (one_mul p).symm (by decide) hp.pos hq hs box second.symm even support
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors hr hp.eq_one_or_self_of_dvd dec)

private theorem negativeReciprocity (hq : q % 2 = 1) (hr3 : r % 4 = 3) :
    jacobiSym (-(r : ℤ)) q = jacobiSym (q : ℤ) r := by
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr hq), ZMod.χ₄_nat_eq_if_mod_four, hq]
  rcases Nat.odd_mod_four_iff.mp hq with h1 | h3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by rw [Nat.odd_iff]; omega) h1]
    simp [h1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hr3 h3]
    simp [h3]

/-- Reciprocity transfers the sign to the actual next remainder. -/
theorem signOnRemainder (hr : p % 4 = 1) (hq : q % 2 = 1) (hr3 : r % 4 = 3)
    (first : p + r = X * q) (second : q + s = m * r) :
    jacobiSym (q : ℤ) p = jacobiSym (-(s : ℤ)) r := by
  have oddQ := Nat.odd_iff.mpr hq
  have modP : jacobiSym (p : ℤ) q = jacobiSym (-(r : ℤ)) q := by
    apply jacobiSym.mod_left'
    have rep : (p : ℤ) = -(r : ℤ) + X * (q : ℤ) := by
      rw [← Nat.cast_mul, ← first, Nat.cast_add]
      ring
    rw [rep, Int.add_mul_emod_self_right]
  have modQ : jacobiSym (q : ℤ) r = jacobiSym (-(s : ℤ)) r := by
    apply jacobiSym.mod_left'
    have rep : (q : ℤ) = -(s : ℤ) + m * (r : ℤ) := by
      rw [← Nat.cast_mul, ← second, Nat.cast_add]
      ring
    rw [rep, Int.add_mul_emod_self_right]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' oddQ hr, modP,
    negativeReciprocity hq hr3, modQ]

private theorem stripSquare {a b d t : ℕ} (sq : t ^ 2 * b = d)
    (hn : jacobiSym (d : ℤ) a ≠ 0) :
    jacobiSym (b : ℤ) a = jacobiSym (d : ℤ) a := by
  rw [← sq, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left] at hn ⊢
  rcases jacobiSym.trichotomy (t : ℤ) a with h | h | h <;> simp [h] at hn ⊢

/-- A variable odd part d is allowed. The negative sign supplies the
remaining factor two, even when the support of d is split between c and m. -/
theorem ofTwiceOddRemainder {d : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    (hq : 0 < q) (hd : d % 2 = 1) (unit : jacobiSym (d : ℤ) p = 1)
    (first : p + r = 4 * c * q) (second : q + 2 * d = m * r)
    (hit : d ∣ c * m ^ 2) (neg : jacobiSym (q : ℤ) p = -1) : OrderedTarget p := by
  have hr : p % 4 = 1 := by omega
  apply ofSupportedRemainder hp hr hq first second
  apply (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd)).mul_dvd_of_dvd_of_dvd _ hit
  by_contra bad
  have oddC : c % 2 = 1 := by
    by_contra h
    exact bad (dvd_mul_of_dvd_left (by omega : 2 ∣ c) _)
  have oddM : m % 2 = 1 := by
    by_contra h
    have hd2 : 2 ∣ m ^ 2 := (show 2 ∣ m by omega).trans (dvd_pow_self m (by decide))
    exact bad (dvd_mul_of_dvd_right hd2 _)
  have hr3 : r % 4 = 3 := by rw [mul_assoc] at first; omega
  have oddQ : q % 2 = 1 := by
    have aux : (q + 2 * d) % 2 = 1 := by
      rw [second, Nat.mul_mod, oddM, show r % 2 = 1 by omega]
    omega
  have hr8 : r % 8 = 3 := by
    have aux : c * q % 2 = 1 := by rw [Nat.mul_mod, oddC, oddQ]
    rw [mul_assoc] at first
    omega
  have j2 : jacobiSym (-2) r = 1 := by
    rw [jacobiSym.at_neg_two (by rw [Nat.odd_iff]; omega), ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [hr8, show r % 2 = 1 by omega]
  rw [signOnRemainder hr oddQ hr3 first second, Nat.cast_mul, neg_mul_eq_neg_mul,
    Nat.cast_ofNat, jacobiSym.mul_left, j2, one_mul] at neg
  obtain ⟨b, t, _, _, sq, sf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < d)
  have div : b ∣ d := ⟨t ^ 2, by rw [Nat.mul_comm, sq]⟩
  have oddB : b % 2 = 1 := by
    by_contra h
    have := (show 2 ∣ b by omega).trans div
    omega
  have supp : b ∣ c * m := by
    apply (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    refine (div.trans hit).trans ⟨c, by ring⟩
  have bq : b ∣ c * q := by
    have both : b ∣ c * q + c * (2 * d) := by
      rw [← Nat.mul_add, second, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left supp r
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right div 2) c)).mpr both
  obtain ⟨w, hw⟩ := bq
  have mod : jacobiSym (p : ℤ) b = jacobiSym (-(r : ℤ)) b := by
    have hb : p + r = 4 * w * b := by rw [first, Nat.mul_assoc, hw]; ring
    have rep : (p : ℤ) = -(r : ℤ) + ((4 * w : ℕ) : ℤ) * (b : ℤ) := by
      rw [← Nat.cast_mul, ← hb, Nat.cast_add]
      ring
    apply jacobiSym.mod_left'
    rw [rep, Int.add_mul_emod_self_right]
  have clash : (1 : ℤ) = -1 := by
    calc
      _ = jacobiSym (d : ℤ) p := unit.symm
      _ = jacobiSym (b : ℤ) p := (stripSquare sq (by rw [unit]; decide)).symm
      _ = jacobiSym (b : ℤ) r := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr oddB) hr, mod,
          negativeReciprocity oddB hr3]
      _ = jacobiSym (d : ℤ) r := stripSquare sq (by rw [neg]; decide)
      _ = _ := neg
  contradiction

/-- The remainder two works when the first quotient is a multiple of
four or the second is even. In the odd second-quotient case reciprocity
supplies the extra factor of two in the first quotient. -/
theorem ofRemainderTwo (hp : p.Prime) (hp8 : p % 8 = 1) (hq : 0 < q)
    (first : p + r = X * q) (second : q + 2 = m * r)
    (parity : 4 ∣ X ∨ 2 ∣ m) (neg : jacobiSym (q : ℤ) p = -1) : OrderedTarget p := by
  have hr : p % 4 = 1 := by omega
  by_cases ev : 2 ∣ m
  · apply ofScaledRemainder hp hr hq first second ev _ neg
    rw [Nat.cast_ofNat, jacobiSym.at_two (by rw [Nat.odd_iff]; omega),
      ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hp8, show p % 2 = 1 by omega]
  obtain ⟨c, rfl⟩ := parity.resolve_right ev
  exact ofTwiceOddRemainder (d := 1) hp hp8 hq (by decide)
    (by rw [Nat.cast_one, jacobiSym.one_left]) first (by simpa using second) (one_dvd _) neg

end ErdosStraus.ShortNegativeFraction
