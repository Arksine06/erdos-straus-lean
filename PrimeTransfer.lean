import CoverElevenSeventeen
import Mathlib.Tactic.Linarith

/-! # Transferring a supplied solution between prime inputs

The two directions exchange the denominator patterns. The source equations
force the coprimalities needed to combine congruences. A positive integral
descent excludes a source modulus divisible by the entire source input.
-/

namespace ErdosStraus.PrimeTransfer

open ErdosStraus.Upstream ErdosStraus.ElevenSeventeen

variable {p q f a b u B h k t K s : ℕ}

/-- For s at least three there is no positive integral pair on this conic. -/
theorem noPositivePair (hk : 0 < K) (hs : 3 ≤ s) :
    ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (x + y)^2 + 4 * K = 4 * K * s * x * y := by
  classical
  intro pair
  let P (x : ℕ) := ∃ y : ℕ, 0 < x ∧ x ≤ y ∧
    (x + y)^2 + 4 * K = 4 * K * s * x * y
  have somePair : ∃ x, P x := by
    obtain ⟨x, y, hx, hy, eq⟩ := pair
    rcases le_total x y with le | le
    · exact ⟨x, y, hx, le, eq⟩
    · exact ⟨y, x, hy, le, by rw [Nat.add_comm y x, eq]; ring⟩
  let x := Nat.find somePair
  obtain ⟨y, hx, hxy, eq⟩ : P x := Nat.find_spec somePair
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have cross : (2*x + y) * y + (x^2 + 4*K) = (4*K*s*x)*y := by
    rw [← eq]; ring
  have bound : 2*x + y ≤ 4*K*s*x :=
    Nat.le_of_mul_le_mul_right (by rw [← cross]; omega) hy
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le bound
  have prod : y * z = x^2 + 4*K := by
    rw [hz, Nat.add_mul _ z, Nat.mul_comm z y] at cross
    exact (Nat.add_left_cancel cross).symm
  have pos : 0 < z := Nat.pos_of_mul_pos_left (by rw [prod]; omega : 0 < y * z)
  have diag : 4*x^2 + 4*K < 4*K*s*x*x := by
    have xp : 0 < x ^ 2 := Nat.pow_pos hx
    have a1 : x^2 ≤ K*x^2 := Nat.le_mul_of_pos_left _ hk
    have a2 : K ≤ K*x^2 := Nat.le_mul_of_pos_right _ xp
    have a3 := Nat.mul_le_mul_right (K*x^2) hs
    rw [show 4*K*s*x*x = 4*(s*(K*x^2)) by ring]
    omega
  have smaller : z < x := by
    by_contra! ge
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hxy
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ge
    rw [hz, hm, hn] at diag
    rw [hm, hn] at prod
    nlinarith [Nat.zero_le (m*n)]
  have next : (z + x)^2 + 4 * K = 4 * K * s * z * x := by
    calc
      _ = z * (2*x + y + z) := by
        rw [show (z+x)^2 + 4*K = z^2 + 2*x*z + (x^2 + 4*K) by ring, ← prod]
        ring
      _ = _ := by rw [← hz]; ring
  have minimal : x ≤ z := Nat.find_min' somePair ⟨x, pos, smaller.le, next⟩
  exact (Nat.not_le_of_lt smaller) minimal

/-- The whole source input cannot divide the quotient B in the first pattern. -/
theorem sourceNotDvd (hk : 0 < k) (ht : 0 < t)
    (source : q * B + 1 = 4 * k * a * b) (sum : B * t = a + b) :
    ¬ q ∣ B := by
  rintro ⟨s, hs⟩
  have mod4 : q ^ 2 * s % 4 = 3 := by
    have balance : q ^ 2 * s + 1 = 4 * (k * a * b) := by
      rw [show q ^ 2 * s = q * B by rw [hs]; ring, source]
      ring
    omega
  have low : 3 ≤ s := by
    have fin : ∀ r j : Fin 4, r.val ^ 2 % 4 * j.val % 4 = 3 → j.val = 3 := by decide
    rw [Nat.mul_mod, Nat.pow_mod] at mod4
    have e := fin ⟨q % 4, Nat.mod_lt _ (by decide)⟩ ⟨s % 4, Nat.mod_lt _ (by decide)⟩ mod4
    dsimp only at e
    omega
  have key : 4*k*a*t*B = q*B + (4*k*a^2 + 1) := by
    calc
      _ = 4*k*a*(B*t) := by ring
      _ = 4*k*a*b + 4*k*a^2 := by rw [sum]; ring
      _ = _ := by rw [← source]; ring
  have lt : q < 4*k*a*t := Nat.lt_of_mul_lt_mul_right (by rw [key]; omega :
    q * B < 4*k*a*t*B)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le lt.le
  have prod : q*d*s = 4*k*a^2 + 1 := by
    rw [hd, Nat.add_mul] at key
    have h' := Nat.add_left_cancel key
    rw [hs] at h'
    exact (show q*d*s = d*(q*s) by ring).trans h'
  apply noPositivePair (Nat.mul_pos hk (Nat.pow_pos ht : 0 < t ^ 2)) low
  refine ⟨q, d, ?_, by omega, ?_⟩
  · by_contra! hq
    rw [show q = 0 by omega, Nat.zero_mul, Nat.zero_mul] at prod
    omega
  · calc
      _ = 4*(k*t^2)*(4*k*a^2 + 1) := by rw [← hd]; ring
      _ = _ := by rw [← prod]; ring

/-- Extract the first source quotient and its coprimality from the raw equation. -/
theorem firstSource (prime : q.Prime) (hk : 0 < k) (ha : 0 < a)
    (hb : 0 < b) (ht : 0 < t)
    (balance : 4*k*a*b*t = q*(a+b) + t) :
    t < q ∧ ∃ B, q*B + 1 = 4*k*a*b ∧ B*t = a+b ∧ q.Coprime B := by
  have ha' : a ≤ a*b := Nat.le_mul_of_pos_right _ hb
  have hb' : b ≤ a*b := Nat.le_mul_of_pos_left _ ha
  have hk' : a*b ≤ k*(a*b) := Nat.le_mul_of_pos_left _ hk
  have small : a+b+1 < 4*k*a*b := by
    rw [show 4*k*a*b = 4*(k*(a*b)) by ring]
    omega
  have lt : t < q := by
    apply Nat.lt_of_mul_lt_mul_right (a := a+b)
    have bound := (Nat.mul_lt_mul_right ht).mpr small
    rw [balance, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a+b) t] at bound
    omega
  have cop := prime.coprime_iff_not_dvd.mpr (fun h => lt.not_ge (Nat.le_of_dvd ht h))
  have div : t ∣ q*(a+b) := by
    apply (Nat.dvd_add_iff_left (dvd_refl t)).mpr
    rw [← balance]
    exact Nat.dvd_mul_left _ _
  obtain ⟨B, hB⟩ := cop.symm.dvd_of_dvd_mul_left div
  have sum := (Nat.mul_comm B t).trans hB.symm
  have source : q*B + 1 = 4*k*a*b := by
    apply Nat.eq_of_mul_eq_mul_right ht
    rw [balance, ← sum]
    ring
  exact ⟨lt, B, source, sum,
    prime.coprime_iff_not_dvd.mpr (sourceNotDvd hk ht source sum)⟩

/-- A hit modulo the entire first source modulus gives a second-pattern row. -/
theorem firstToSecondAt (prime : p.Prime) (res : p % 4 = 1)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (source : h + 1 = 4*k*a*b) (hit : h ∣ p*b+a) : OrderedTarget p := by
  have ht := Nat.mul_pos (Nat.mul_pos hk ha) hb
  have shift : h + 1 = 4 * (k*a*b) := by rw [source]; ring
  have cop : h.Coprime b := by
    have div : h.gcd b ∣ h+1 := by
      rw [source]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left _ _)).mpr div)
  have row : h ∣ 4*(k*a^2)+p := by
    apply cop.dvd_of_dvd_mul_left
    rw [show b*(4*(k*a^2)+p) = p*b+a+h*a by
      calc
        _ = p*b + (4*k*a*b)*a := by ring
        _ = _ := by rw [← source]; ring]
    exact Nat.dvd_add hit (Nat.dvd_mul_right _ _)
  have sq : k*a^2 ∣ (k*a*b)^2 := ⟨k*b^2, by ring⟩
  exact orderedOfComplement prime res ht (Nat.coprime_one_right _)
    (Nat.one_mul p) (by omega) shift sq row

/-- The source coprimality used in this transfer is forced by descent. -/
theorem firstToSecond (prime : p.Prime) (res : p % 4 = 1)
    (smallPrime : q.Prime) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (source : q*B+1 = 4*k*a*b) (sum : B*t = a+b)
    (align : B ∣ p-1) (hit : q ∣ p*b+a) : OrderedTarget p := by
  have cop := smallPrime.coprime_iff_not_dvd.mpr (sourceNotDvd hk ht source sum)
  have full : B ∣ p*b+a := by
    have eq : p*b+a = (p-1)*b + B*t := by
      calc
        _ = ((p-1)+1)*b + a := by rw [Nat.sub_add_cancel prime.pos]
        _ = _ := by rw [sum]; ring
    rw [eq]
    exact Nat.dvd_add (dvd_mul_of_dvd_left align _) (Nat.dvd_mul_right _ _)
  exact firstToSecondAt prime res hk ha hb source (cop.mul_dvd_of_dvd_of_dvd hit full)

/-- No source quotient is needed as a separate witness. -/
theorem firstToSecondOfBalance (prime : p.Prime) (res : p % 4 = 1)
    (smallPrime : q.Prime) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (balance : 4*k*a*b*t = q*(a+b) + t)
    (align : (a+b)/t ∣ p-1) (hit : q ∣ p*b+a) : OrderedTarget p := by
  obtain ⟨_, B, source, sum, _⟩ := firstSource smallPrime hk ha hb ht balance
  rw [← sum, Nat.mul_div_cancel _ ht] at align
  exact firstToSecond prime res smallPrime hk ha hb ht source sum align hit

/-- In the second source pattern, twice the entire product fab is at most q. -/
theorem secondBound (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (balance : 4*f*a*b*u = a+b+q*u) : 2*(f*a*b) ≤ q := by
  have ha' : a ≤ a*b := Nat.le_mul_of_pos_right _ hb
  have hb' : b ≤ a*b := Nat.le_mul_of_pos_left _ ha
  have h1 : a*b ≤ f*a*b := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hf
  have h2 : f*a*b ≤ f*a*b*u := Nat.le_mul_of_pos_right _ hu
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [show 4*f*a*b*u = 4*(f*a*b*u) by ring] at balance
  rw [Nat.mul_assoc 2]
  omega

/-- A second-pattern source at an odd prime forces both units. -/
theorem secondUnits (prime : q.Prime) (odd : 2 < q)
    (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (balance : 4*f*a*b*u = a+b+q*u) :
    q.Coprime b ∧ q.Coprime (4*(f*u)) := by
  have bound := secondBound hf ha hb hu balance
  have par := prime.eq_two_or_odd.resolve_left (by omega)
  have hb' : b ≤ f*a*b := Nat.le_mul_of_pos_left _ (Nat.mul_pos hf ha)
  have ha' : a ≤ f*a*b := le_trans (Nat.le_mul_of_pos_left a hf)
    (Nat.le_mul_of_pos_right _ hb)
  have hf' : f ≤ f*a*b := le_trans (Nat.le_mul_of_pos_right f ha)
    (Nat.le_mul_of_pos_right _ hb)
  have div : u ∣ a+b := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left u q)).mpr
    rw [← balance]
    exact Nat.dvd_mul_left _ _
  have small := Nat.le_of_dvd (by omega : 0 < a+b) div
  have unit (n : ℕ) (hn : 0 < n) (lt : n < q) : q.Coprime n :=
    prime.coprime_iff_not_dvd.mpr (fun h => lt.not_ge (Nat.le_of_dvd hn h))
  have two := unit 2 (by decide) odd
  exact ⟨unit b hb (by omega), (two.mul_right two).mul_right
    ((unit f hf (by omega)).mul_right (unit u hu (by omega)))⟩

/-- The source determines a positive shift and the fixed divisor test. -/
theorem secondShift (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (balance : 4*f*a*b*u = a+b+q*u) (scale : B = f*u)
    (shift : h+1 = 4*a*B) :
    0 < h ∧ h < 2*q*B ∧ h*b = a+q*u ∧ h ∣ 4*(q*B*u)+1 := by
  have hB : 0 < B := scale.symm ▸ Nat.mul_pos hf hu
  have pos : 0 < h := by
    have pos' := Nat.mul_pos ha hB
    rw [Nat.mul_assoc] at shift
    omega
  have bound : 2*a ≤ q := by
    have ha' : a ≤ f*a*b := le_trans (Nat.le_mul_of_pos_left a hf)
      (Nat.le_mul_of_pos_right _ hb)
    have := secondBound hf ha hb hu balance
    omega
  have small : h < 2*q*B := by
    have := Nat.mul_le_mul_right B bound
    rw [Nat.mul_assoc] at this shift
    rw [Nat.mul_assoc]
    omega
  have cross : h*b = a + q*u := by
    apply Nat.add_right_cancel (m := b)
    calc
      _ = (h+1)*b := by ring
      _ = 4*f*a*b*u := by rw [shift, scale]; ring
      _ = _ := by rw [balance]; ring
  refine ⟨pos, small, cross, ?_⟩
  apply (Nat.dvd_add_iff_left (dvd_refl h)).mpr
  rw [show 4*(q*B*u)+1+h = h*(4*B*b) by
    calc
      _ = 4*B*(q*u) + (h+1) := by ring
      _ = 4*B*(a+q*u) := by rw [shift]; ring
      _ = _ := by rw [← cross]; ring]
  exact Nat.dvd_mul_right _ _

/-- The full period condition alone suffices even for a composite source. -/
theorem secondToFirstAt (prime : p.Prime) (res : p % 4 = 1)
    (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (balance : 4*f*a*b*u = a+b+q*u) (scale : B = f*u)
    (shift : h+1 = 4*a*B) (full : 4*q*B ∣ p+h) : OrderedTarget p := by
  obtain ⟨pos, small, _, test⟩ := secondShift hf ha hb hu balance scale shift
  have size := Nat.le_of_dvd (Nat.add_pos_left prime.pos h) full
  rw [Nat.mul_assoc] at size small
  obtain ⟨j, hj⟩ := full
  have eq : h+p = 4*(q*B*j) := by rw [Nat.add_comm h p, hj]; ring
  have ht : 0 < q*B*j := by omega
  have low : q*B*j < p := by omega
  have unit : (q*B*j).Coprime p :=
    (prime.coprime_iff_not_dvd.mpr (fun hdiv => low.not_ge (Nat.le_of_dvd ht hdiv))).symm
  have sq : q*B*u ∣ (q*B*j)^2 := by
    refine ⟨q*f*j^2, ?_⟩
    rw [scale]
    ring
  exact orderedOfComplement prime res ht unit (Nat.mul_one p) pos eq sq test

/-- The two congruences lift a second-pattern source solution to the first test. -/
theorem secondToFirst (prime : p.Prime) (res : p % 4 = 1)
    (smallPrime : q.Prime) (odd : 2 < q)
    (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (balance : 4*f*a*b*u = a+b+q*u)
    (align : 4*(f*u) ∣ p-1) (hit : q ∣ p*b+a) : OrderedTarget p := by
  obtain ⟨ub, cop⟩ := secondUnits smallPrime odd hf ha hb hu balance
  let h := 4*a*(f*u)-1
  have shift : h+1 = 4*a*(f*u) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by decide) ha) (Nat.mul_pos hf hu))
  have cross := (secondShift hf ha hb hu balance rfl shift).2.2.1
  have small : q ∣ p+h := by
    apply ub.dvd_of_dvd_mul_right
    rw [Nat.add_mul, cross, ← Nat.add_assoc]
    exact Nat.dvd_add hit (Nat.dvd_mul_right _ _)
  have large : 4*(f*u) ∣ p+h := by
    have eq : p+h = p-1 + 4*(f*u)*a := by
      rw [show 4*(f*u)*a = h+1 by rw [shift]; ring]
      have := prime.pos
      omega
    rw [eq]
    exact Nat.dvd_add align (Nat.dvd_mul_right _ _)
  apply secondToFirstAt prime res hf ha hb hu balance rfl shift
  rw [show 4*q*(f*u) = q*(4*(f*u)) by ring]
  exact cop.mul_dvd_of_dvd_of_dvd small large

end ErdosStraus.PrimeTransfer
