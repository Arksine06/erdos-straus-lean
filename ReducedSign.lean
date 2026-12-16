import ReducedDefect
import ShortNegativeFraction

/-!
# Quadratic signs on reduced defects

The sign is determined by the endpoint modulo the reduced defect.
The modulus and the reduced defect need not be prime.
-/

namespace ErdosStraus.ReducedDefect

open ErdosStraus.Upstream

variable {p q z M Z x : ℕ}

private theorem shift (u v w : ℤ) (d : ℕ) (h : u = v + w * d) :
    jacobiSym u d = jacobiSym v d := by
  apply jacobiSym.mod_left'
  rw [h, Int.add_mul_emod_self_right]

private theorem signFactor (eq : q + 1 = 4 * Z) (div : x ∣ Z) :
    jacobiSym (x : ℤ) q = 1 := by
  have rem : q % 4 = 3 := by omega
  have odd : q % 2 = 1 := by omega
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x % 2 = 1
    · have neg : jacobiSym (-(q : ℤ)) x = 1 := by
        obtain ⟨k, hk⟩ := div
        apply Eq.trans _ (jacobiSym.one_left x)
        apply shift _ _ (-4 * (k : ℤ))
        have hq : (q : ℤ) + 1 = 4 * ((x : ℤ) * k) := by
          rw [hk] at eq
          exact_mod_cast eq
        linear_combination -hq
      rw [jacobiSym.neg _ (Nat.odd_iff.mpr hx), ZMod.χ₄_nat_eq_if_mod_four, hx] at neg
      rcases Nat.odd_mod_four_iff.mp hx with h1 | h3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.mpr odd)]
        simpa [h1] using neg
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 rem]
        simpa [h3] using neg
    · obtain ⟨k, rfl⟩ := (show 2 ∣ x by omega)
      have large := Nat.pos_of_dvd_of_pos div (by omega : 0 < Z)
      have dk : k ∣ Z := (Nat.dvd_mul_left _ _).trans div
      have ev : 2 ∣ Z := (Nat.dvd_mul_right _ _).trans div
      have r8 : q % 8 = 7 := by omega
      rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, ih k (by omega) dk,
        jacobiSym.at_two (Nat.odd_iff.mpr odd), ZMod.χ₈_nat_eq_if_mod_eight]
      simp [r8, odd]

/-- The square divisibility test forces the negative Jacobi symbol
on the whole product modulus, even when the modulus is composite. -/
theorem supportSign (four : 4 ∣ z) (square : 4 * z ∣ (q + 1) ^ 2) :
    jacobiSym (-(z : ℤ)) q = -1 := by
  obtain ⟨l, rfl⟩ := four
  have div : 4 ∣ q + 1 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact dvd_trans (show 4 ^ 2 ∣ 4 * (4 * l) from ⟨l, by ring⟩) square
  obtain ⟨Z, eq⟩ := div
  have sq : l ∣ Z * Z := by
    rw [eq, mul_pow, ← mul_assoc, ← pow_two] at square
    rw [← pow_two]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4 ^ 2) square
  obtain ⟨x, y, dx, dy, rfl⟩ := Nat.dvd_mul.mp sq
  have odd : q % 2 = 1 := by omega
  have two : jacobiSym 2 q ≠ 0 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr odd), ZMod.χ₈_nat_eq_if_mod_eight, odd]
    rcases (show q % 8 = 3 ∨ q % 8 = 7 by omega) with h | h <;> simp [h]
  have sf : jacobiSym 4 q = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by decide, jacobiSym.mul_left]
    rcases (jacobiSym.trichotomy 2 q).resolve_left two with h | h <;> rw [h] <;> decide
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr odd), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    jacobiSym.mul_left, jacobiSym.mul_left, sf, signFactor eq dx, signFactor eq dy,
    ZMod.χ₄_nat_eq_if_mod_four, odd, show q % 4 = 3 by omega]
  decide

namespace Lift

variable (t : Lift p q z M)

private theorem shiftSign (hr : p % 4 = 1) (odd : q % 2 = 1)
    (side : p + z = q * t.N ∨ p * z + 1 = q * t.N) :
    jacobiSym (q : ℤ) p = jacobiSym (-(z : ℤ)) q := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr odd) hr]
  rcases side with eq | eq
  · apply shift _ _ (t.N : ℤ)
    rw [← Nat.cast_mul, mul_comm t.N, ← eq, Nat.cast_add]
    ring
  · have prod : jacobiSym (p : ℤ) q * jacobiSym (-(z : ℤ)) q = 1 := by
      rw [← jacobiSym.mul_left]
      apply Eq.trans _ (jacobiSym.one_left q)
      apply shift _ _ (-(t.N : ℤ))
      rw [neg_mul, ← Nat.cast_mul, mul_comm t.N, ← eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    rcases jacobiSym.trichotomy (p : ℤ) q with h | h | h <;>
      simp [h] at prod ⊢ <;> omega

/-- A nonresidue forces the negative endpoint to be a quadratic residue
in the Jacobi sense at the reduced defect. -/
theorem sign (hr : p % 4 = 1) :
    jacobiSym (q : ℤ) p * jacobiSym (-(z : ℤ)) t.R = -1 := by
  have test := t.support.trans (pow_dvd_pow_of_dvd t.rem 2)
  have four : 4 ∣ q * t.R + 1 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact (show 4 ^ 2 ∣ 4 * z by rw [pow_two]; exact mul_dvd_mul_left _ t.four).trans test
  have odd : q % 2 = 1 := by
    by_contra bad
    have := dvd_mul_of_dvd_left (show 2 ∣ q by omega) t.R
    omega
  have : NeZero q := ⟨t.qpos.ne'⟩
  have : NeZero t.R := ⟨t.rpos.ne'⟩
  rw [t.shiftSign hr odd t.face, ← jacobiSym.mul_right]
  exact supportSign t.four test

/-- At defect three the sign specifies the unique possible endpoint
residue. -/
theorem endpointThree (hr : p % 4 = 1) (neg : jacobiSym (q : ℤ) p = -1)
    (size : t.R = 3) : z % 3 = 2 := by
  have h := t.sign hr
  rw [neg, neg_one_mul, size] at h
  by_contra bad
  rcases (show z % 3 = 0 ∨ z % 3 = 1 by omega) with h0 | h1
  · have eq : jacobiSym (-(z : ℤ)) 3 = jacobiSym 0 3 := by
      apply jacobiSym.mod_left'
      norm_num
      omega
    rw [eq, jacobiSym.zero_left (by decide : 1 < 3)] at h
    omega
  · have eq : jacobiSym (-(z : ℤ)) 3 = jacobiSym (-1) 3 := by
      apply jacobiSym.mod_left'
      norm_num
      omega
    rw [eq, jacobiSym.at_neg_one (by decide : Odd 3), ZMod.χ₄_nat_eq_if_mod_four] at h
    norm_num at h

/-- Unless the modulus has consumed the factor three, this endpoint
automatically succeeds when the prime is one modulo twelve. -/
theorem ofThree (hp : p.Prime) (hr : p % 12 = 1)
    (neg : jacobiSym (q : ℤ) p = -1) (size : t.R = 3) (free : ¬ 3 ∣ q) :
    OrderedTarget p := by
  have mod4 : p % 4 = 1 := by omega
  have z3 := t.endpointThree mod4 neg size
  have prod : 3 ∣ q * t.N := by
    rcases t.face with h | h
    · rw [← h]; omega
    · rw [← h]
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, z3, show p % 3 = 1 by omega]
  have hit := ((show Nat.Prime 3 by decide).dvd_mul.mp prod).resolve_left free
  exact t.ofFactor hp mod4 (by decide : 0 < 3) hit (by rw [size])

/-- At defect five there are exactly two possible endpoint residues
under the negative-sign hypothesis. -/
theorem endpointFive (hr : p % 4 = 1) (neg : jacobiSym (q : ℤ) p = -1)
    (size : t.R = 5) : z % 5 = 1 ∨ z % 5 = 4 := by
  have h := t.sign hr
  rw [neg, neg_one_mul, size] at h
  by_contra bad
  rcases (show z % 5 = 0 ∨ z % 5 = 2 ∨ z % 5 = 3 by omega) with h0 | h2 | h3
  · have eq : jacobiSym (-(z : ℤ)) 5 = jacobiSym 0 5 := by
      apply jacobiSym.mod_left'
      norm_num
      omega
    rw [eq, jacobiSym.zero_left (by decide : 1 < 5)] at h
    omega
  · have eq : jacobiSym (-(z : ℤ)) 5 = jacobiSym (-2) 5 := by
      apply jacobiSym.mod_left'
      norm_num
      omega
    rw [eq, jacobiSym.at_neg_two (by decide : Odd 5), ZMod.χ₈'_nat_eq_if_mod_eight] at h
    norm_num at h
  · have eq : jacobiSym (-(z : ℤ)) 5 = jacobiSym 2 5 := by
      apply jacobiSym.mod_left'
      norm_num
      omega
    rw [eq, jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_eq_if_mod_eight] at h
    norm_num at h

theorem ofFive (hp : p.Prime) (hr : p % 4 = 1) (mod5 : p % 5 = 1 ∨ p % 5 = 4)
    (neg : jacobiSym (q : ℤ) p = -1) (size : t.R = 5)
    (free : ¬ 5 ∣ q) (diff : z % 5 ≠ p % 5) : OrderedTarget p := by
  have z5 := t.endpointFive hr neg size
  have prod : 5 ∣ q * t.N := by
    rcases t.face with h | h
    · rw [← h]; omega
    · rw [← h]
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod]
      rcases mod5 with h1 | h4
      · rw [h1, show z % 5 = 4 by omega]
      · rw [h4, show z % 5 = 1 by omega]
  have hit := ((show Nat.Prime 5 by decide).dvd_mul.mp prod).resolve_left free
  exact t.ofFactor hp hr (by decide : 0 < 5) hit (by rw [size])

end Lift

/-- A nonresidue prime at defect three automatically avoids the only
exceptional prime factor. The argument also works at lifted endpoints. -/
theorem primeThree (hp : p.Prime) (hr : p % 12 = 1) (hq : q.Prime)
    (hz : 0 < z) (four : 4 ∣ z) (neg : jacobiSym (q : ℤ) p = -1)
    (hit : q ∣ p + z ∨ q ∣ p * z + 1) (square : 4 * z ∣ (q * 3 + 1) ^ 2) :
    OrderedTarget p := by
  have free : ¬ 3 ∣ q := by
    intro dv
    have eq := (hq.eq_one_or_self_of_dvd 3 dv).resolve_left (by decide)
    have mod4 : p % 4 = 1 := by omega
    rw [← eq, jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) mod4] at neg
    have same : jacobiSym (p : ℤ) 3 = jacobiSym 1 3 := by
      apply jacobiSym.mod_left'
      norm_num
      omega
    rw [same, jacobiSym.one_left] at neg
    contradiction
  have side : ∃ N, p + z = q * N ∨ p * z + 1 = q * N := by
    rcases hit with ⟨n, h⟩ | ⟨n, h⟩
    · exact ⟨n, Or.inl h⟩
    · exact ⟨n, Or.inr h⟩
  obtain ⟨n, h⟩ := side
  have pos := hq.pos
  let t : Lift p q z (q * 3 + 1) :=
    ⟨n, 3, pos, hz, four, square, h, by decide, by omega, dvd_refl _⟩
  exact t.ofThree hp hr neg rfl free

end ErdosStraus.ReducedDefect
