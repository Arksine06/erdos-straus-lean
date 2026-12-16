import PellBridge

/-!
# Sufficient divisibilities for the two quadratic equations

The transfer factors through a three-variable polynomial. It does not
require squarefree coefficients, an odd gcd or an incidence equality.
Only the final conversion to an ordered rational identity uses primality.
-/

namespace ErdosStraus.PellDivisibility

open ErdosStraus.Universal ErdosStraus.Upstream ErdosStraus.PellBridge

variable {p m n X Y c A : ℕ}

/-- A multiple of four in the middle position gives the second pattern. -/
theorem centralMultiple (hp : 0 < p) (hn : 0 < n) (hx : 0 < X)
    (hc : 0 < c) (eq : 4 * c * n * X = p + n + X) :
    Decomposition p (c * n * X) (p * c * n) (p * c * X) := by
  have box : 4 * c * n * X = 1 * (n + X) + p := by omega
  simpa only [one_mul, mul_one] using
    (denominators (one_mul p).symm (by decide) hp hc hn (by decide) hx box
      (one_mul (n + X)))

/-- A multiple of four at an end gives the second pattern on the other row. -/
theorem endMultiple (hp : 0 < p) (hm : 0 < m) (hy : 0 < Y)
    (hc : 0 < c) (left : m * X = Y + 1) (right : 4 * c * Y = p + X) :
    Decomposition p (c * Y) (p * c * m) (p * c * Y * m) := by
  have box : 4 * c * 1 * Y = 1 * X + p := by simpa [add_comm] using right
  have sum : m * X = 1 + Y := by omega
  simpa only [one_mul, mul_one] using
    (denominators (one_mul p).symm (by decide) hp hc (by decide) hm hy box sum)

/-- A neighboring product of the form 4A + 1 gives the first pattern. -/
theorem neighboringProduct (hp : 0 < p) (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 < A) (left : m * X = Y + 1) (right : n * Y = p + X)
    (adjacent : m * n = 4 * A + 1) :
    Decomposition p (p * A * Y) (A * X) (A * X * Y) := by
  have eq : (4 * A + 1) * Y = p * m + (Y + 1) := by
    rw [← adjacent, Nat.mul_assoc, right, Nat.mul_add, left, Nat.mul_comm m p]
  rw [Nat.add_mul, Nat.one_mul] at eq
  have box : 4 * A * 1 * Y = p * m + 1 := by rw [Nat.mul_one]; omega
  have sum : X * m = 1 + Y := by rw [Nat.mul_comm]; omega
  simpa only [one_mul, mul_one, show A * Y * X = A * X * Y by ring] using
    (denominators (mul_one p).symm hp (by decide) ha (by decide) hx hy box sum)

private theorem oriented (hp : 0 < p) (eq : m * n * X = p + n + X)
    (hit : 4 ∣ m ∨ 4 ∣ n ∨ (m * n) % 4 = 1) :
    ∃ x y z, Decomposition p x y z := by
  have prod : 0 < m * n * X := by omega
  have hx := Nat.pos_of_mul_pos_left prod
  have hmn := Nat.pos_of_mul_pos_right prod
  have hn := Nat.pos_of_mul_pos_left hmn
  have hm := Nat.pos_of_mul_pos_right hmn
  let Y := m * X - 1
  have left : m * X = Y + 1 := by
    have := Nat.mul_pos hm hx
    unfold Y
    omega
  have right : n * Y = p + X := by
    have aux : n * Y + n = p + n + X := by
      calc
        _ = n * (Y + 1) := by ring
        _ = m * n * X := by rw [← left]; ring
        _ = _ := eq
    omega
  have hy : 0 < Y := Nat.pos_of_mul_pos_left (by omega : 0 < n * Y)
  rcases hit with ⟨c, hc⟩ | ⟨c, hc⟩ | mod
  · rw [hc] at eq
    exact ⟨_, _, _, centralMultiple hp hn hx (by omega : 0 < c) eq⟩
  · rw [hc] at right
    exact ⟨_, _, _, endMultiple hp hm hy (by omega : 0 < c) left right⟩
  · have lt : 1 < m * n := by
      by_contra! bad
      have h := Nat.mul_le_mul_right X bad
      omega
    let A := m * n / 4
    have adj : m * n = 4 * A + 1 := by unfold A; omega
    exact ⟨_, _, _, neighboringProduct hp hx hy (by omega : 0 < A) left right adj⟩

/-- A certificate for an arbitrary positive input. The two end variables
can be interchanged. No restrictions on the residues of p are used. -/
theorem ofPolynomial (hp : 0 < p) (eq : m * n * X = p + n + X)
    (hit : 4 ∣ m ∨ 4 ∣ n ∨ 4 ∣ X ∨ (m * n) % 4 = 1 ∨ (m * X) % 4 = 1) :
    ∃ x y z, Decomposition p x y z := by
  have swap : m * X * n = p + X + n := by
    rw [show m * X * n = m * n * X by ring, eq]
    omega
  rcases hit with h | h | h | h | h
  · exact oriented hp eq (Or.inl h)
  · exact oriented hp eq (Or.inr (Or.inl h))
  · exact oriented hp swap (Or.inr (Or.inl h))
  · exact oriented hp eq (Or.inr (Or.inr h))
  · exact oriented hp swap (Or.inr (Or.inr h))

/-- A useful subcase with two entries congruent to three modulo four. -/
theorem ofResidues (hp : 0 < p) (eq : m * n * X = p + n + X)
    (hit : 4 ∣ m ∨ 4 ∣ n ∨ 4 ∣ X ∨
      (m % 4 = 3 ∧ (n % 4 = 3 ∨ X % 4 = 3))) :
    ∃ x y z, Decomposition p x y z := by
  apply ofPolynomial hp eq
  rcases hit with h | h | h | ⟨hm, hn | hx⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [Nat.mul_mod, hm, hn]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [Nat.mul_mod, hm, hx]))))

private theorem squareResidue {e : ℕ} (he : e % 4 = 3) (k : ℕ) :
    4 ∣ e * k ^ 2 ∨ (e * k ^ 2) % 4 = 3 := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨e * r ^ 2, by rw [hr]; ring⟩
  · right
    rw [hr, show e * (2 * r + 1) ^ 2 = 4 * (e * (r ^ 2 + r)) + e by ring]
    simpa using he

/-- Two divisibilities give a decomposition even if neither of the
incidence equalities in PellIncidence holds for the supplied data. -/
theorem ofDivisibilities {e F B R S V W : ℕ} (hp : 0 < p) (he : e % 4 = 3)
    (first : e * F * R ^ 2 = B * S ^ 2 + 1)
    (second : e * B * V ^ 2 = F * W ^ 2 + p)
    (leftDiv : W ∣ R) (rightDiv : S ∣ V) :
    ∃ x y z, Decomposition p x y z := by
  obtain ⟨i, rfl⟩ := leftDiv
  obtain ⟨j, rfl⟩ := rightDiv
  let m := e * i ^ 2
  let n := e * j ^ 2
  let X := F * W ^ 2
  let Y := B * S ^ 2
  have left : m * X = Y + 1 := by
    unfold m X Y
    rw [← first]
    ring
  have right : n * Y = X + p := by
    unfold n X Y
    rw [← second]
    ring
  have eq : m * n * X = p + n + X := by
    calc
      _ = n * (m * X) := by ring
      _ = _ := by rw [left, Nat.mul_add, right]; ring
  apply ofResidues hp eq
  rcases squareResidue he i with h | hm
  · exact Or.inl h
  rcases squareResidue he j with h | hn
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (Or.inr ⟨hm, Or.inl hn⟩))

/-- Ordered rational witnesses for primes congruent to one modulo four. -/
theorem orderedOfDivisibilities {e F B R S V W : ℕ} (hp : p.Prime) (hr : p % 4 = 1)
    (he : e % 4 = 3) (first : e * F * R ^ 2 = B * S ^ 2 + 1)
    (second : e * B * V ^ 2 = F * W ^ 2 + p)
    (leftDiv : W ∣ R) (rightDiv : S ∣ V) : OrderedTarget p := by
  obtain ⟨x, y, z, dec⟩ := ofDivisibilities hp.pos he first second leftDiv rightDiv
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors hr hp.eq_one_or_self_of_dvd dec)

/-- A polynomial certificate has the ordered rational conclusion at a
prime congruent to one modulo four. -/
theorem orderedOfPolynomial (hp : p.Prime) (hr : p % 4 = 1)
    (eq : m * n * X = p + n + X)
    (hit : 4 ∣ m ∨ 4 ∣ n ∨ 4 ∣ X ∨ (m * n) % 4 = 1 ∨ (m * X) % 4 = 1) :
    OrderedTarget p := by
  obtain ⟨x, y, z, dec⟩ := ofPolynomial hp.pos eq hit
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors hr hp.eq_one_or_self_of_dvd dec)

/-- A family of polynomial certificates would imply the upstream assertion.
This hypothesis does not require the two quadratic divisibilities. -/
theorem upstreamOfPolynomial
    (supply : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      ∃ m n X : ℕ, m * n * X = p + n + X ∧
        (4 ∣ m ∨ 4 ∣ n ∨ 4 ∣ X ∨ (m * n) % 4 = 1 ∨ (m * X) % 4 = 1)) :
    ∀ n : ℕ, 2 < n → OrderedTarget n := by
  apply orderedTargetOfPrimeBranch
  intro p hp hr
  obtain ⟨m, n, X, eq, hit⟩ := supply p hp hr
  exact ofPolynomial hp.pos eq hit

end ErdosStraus.PellDivisibility
