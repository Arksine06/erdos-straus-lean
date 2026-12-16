import UnifiedEndpoint

/-! # Fixed-endpoint moves and a sufficient repair step for Type II

Here V + 1 = 4*z and V*t = z + p*A. The residue theorem does not
require either state to give a decomposition. The repair step is conditional
on supplied integer data. It does not assert existence or necessity.
-/

namespace ErdosStraus.EndpointRepair

open ErdosStraus.Universal ErdosStraus.Upstream ErdosStraus.UnifiedEndpoint

variable {p V z t A t' A' c a k G : ℕ}

/-- A state forces the shift to be coprime to the input. -/
theorem shiftCoprime (shift : V + 1 = 4 * z) (state : V * t = z + p * A) :
    p.Coprime V := by
  have hv : p.gcd V ∣ V := Nat.gcd_dvd_right p V
  have hz : p.gcd V ∣ z := by
    rw [Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p V) A), ← state]
    exact dvd_mul_of_dvd_left hv t
  apply Nat.eq_one_of_dvd_one
  rw [Nat.dvd_add_iff_right hv, shift]
  exact dvd_mul_of_dvd_right hz 4

/-- When the other endpoint increases, the two increments have one multiplier. -/
theorem sameStep (hp : 0 < p) (shift : V + 1 = 4 * z)
    (state : V * t = z + p * A) (next : V * t' = z + p * A')
    (le : t ≤ t') : ∃ j : ℕ, t' = t + p * j ∧ A' = A + V * j := by
  have diff : V * (t' - t) = p * (A' - A) := by
    rw [Nat.mul_sub, state, next, Nat.add_sub_add_left, Nat.mul_sub]
  have div : p ∣ t' - t := by
    apply (shiftCoprime shift state).dvd_of_dvd_mul_left
    rw [diff]
    exact Nat.dvd_mul_right _ _
  obtain ⟨j, hj⟩ := div
  have ht : t' = t + p * j := by rw [← hj, Nat.add_sub_of_le le]
  refine ⟨j, ht, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  apply Nat.add_left_cancel (n := z)
  calc
    z + p * A' = V * t' := next.symm
    _ = V * t + V * (p * j) := by rw [ht, Nat.mul_add]
    _ = z + p * (A + V * j) := by rw [state]; ring

/-- The endpoint residue survives arbitrary changes of the defect. -/
theorem residue (hp : 0 < p) (shift : V + 1 = 4 * z)
    (state : V * t = z + p * A) (next : V * t' = z + p * A') :
    t' % p = t % p := by
  rcases Nat.le_total t t' with h | h
  · obtain ⟨j, hj, _⟩ := sameStep hp shift state next h
    rw [hj, Nat.add_mul_mod_self_left]
  · obtain ⟨j, hj, _⟩ := sameStep hp shift next state h
    rw [hj, Nat.add_mul_mod_self_left]

/-- An increase by a prescribed multiple always remains a state. -/
theorem liftState (state : V * t = z + p * A) (j : ℕ) :
    V * (t + p * j) = z + p * (A + V * j) := by
  rw [Nat.mul_add, state]
  ring

/-- Two simultaneous lifts at an aligned pair preserve the input. -/
theorem liftPair (bal : 4 * z * t = z + t + p * A) (i j : ℕ)
    (sz : V + 1 = 4 * z) {R : ℕ} (st : R + 1 = 4 * t) :
    4 * (z + p * i) * (t + p * j) =
      (z + p * i) + (t + p * j) + p * (A + i * R + j * V + 4 * p * i * j) := by
  calc
    _ = 4 * z * t + (4 * t) * p * i + (4 * z) * p * j + 4 * p ^ 2 * i * j := by ring
    _ = _ := by rw [bal, ← st, ← sz]; ring

/-- Parity supplies the missing factor in the square divisibility. -/
theorem repairSquare (base : z = c * a * k) (factor : G * (V + a ^ 2) = 2 * c * k ^ 2)
    (parity : 2 ∣ V + a ^ 2) : G * a ^ 2 ∣ z ^ 2 := by
  obtain ⟨u, hu⟩ := parity
  have core : c * k ^ 2 = G * u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    calc
      _ = 2 * c * k ^ 2 := by ring
      _ = G * (V + a ^ 2) := factor.symm
      _ = _ := by rw [hu]; ring
  refine ⟨c * u, ?_⟩
  calc
    z ^ 2 = c * a ^ 2 * (c * k ^ 2) := by rw [base]; ring
    _ = G * a ^ 2 * (c * u) := by rw [core]; ring

/-- Taking a full step backwards preserves positivity and the state equation. -/
theorem lowerState (hz : 0 < z) (state : V * t = z + p * A)
    (step : G * (V + a ^ 2) = A) :
    p * G < t ∧ V * (t - p * G) = z + p * (G * a ^ 2) := by
  have h : V * t = z + p * (G * a ^ 2) + V * (p * G) := by
    rw [state, ← step]
    ring
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := V)
    rw [h]
    exact Nat.lt_add_of_pos_left (Nat.add_pos_left hz _)
  · rw [Nat.mul_sub, h, Nat.add_sub_cancel]

/-- The supplied integral quotient gives positive denominators for the same input. -/
theorem repair (hp : 0 < p) (hz : 0 < z) (shift : V + 1 = 4 * z)
    (state : V * t = z + p * A) (base : z = c * a * k) (form : A = 2 * c * k ^ 2)
    (step : G * (V + a ^ 2) = A) (parity : 2 ∣ V + a ^ 2) :
    Decomposition p (p * z) (p * (t - p * G)) (z * (t - p * G) / (G * a ^ 2)) := by
  obtain ⟨ht, eq⟩ := lowerState hz state step
  have bal : V * (t - p * G) = 1 * z + p * (G * a ^ 2) := by rw [eq, one_mul]
  simpa only [one_mul] using
    recover hp hz (Nat.sub_pos_of_lt ht) (one_mul p) shift bal
      (shiftUnit shift (Nat.coprime_one_right z)) (repairSquare base (step.trans form) parity)

/-- For a prime congruent to one modulo four this yields the ordered statement. -/
theorem orderedRepair (prime : p.Prime) (res : p % 4 = 1)
    (hz : 0 < z) (shift : V + 1 = 4 * z)
    (state : V * t = z + p * A) (base : z = c * a * k) (form : A = 2 * c * k ^ 2)
    (step : G * (V + a ^ 2) = A) (parity : 2 ∣ V + a ^ 2) :
    OrderedTarget p := by
  apply (strictIffOrderedTarget prime.pos).mp
  exact ErdosStraus.Order.strictOfPrimeDivisors res prime.eq_one_or_self_of_dvd
    (repair prime.pos hz shift state base form step parity)

variable {r j H b : ℕ}

/-- Repair after splitting the last fraction again, with even parameter k = 2j. -/
theorem splitRepair (hp : 0 < p) (hc : 0 < c) (hr : 0 < r) (hj : 0 < j)
    (balance : p + 2 * c + r = 8 * c * j * r) :
    Decomposition p (2 * c * j * r) (2 * p * c * j) (p * j * r) := by
  have two : 0 < (2 : ℕ) := by decide
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two hc) hj) hr,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two hp) hc) hj,
    Nat.mul_pos (Nat.mul_pos hp hj) hr, ?_⟩
  calc
    _ = 2 * c * p ^ 2 * j ^ 2 * r * (8 * c * j * r) := by ring
    _ = 2 * c * p ^ 2 * j ^ 2 * r * (p + 2 * c + r) := by rw [balance]
    _ = _ := by ring

/-- A divisor of H congruent to -1 modulo 4r supplies the two positive parameters. -/
theorem splitWitness (hp : 0 < p) (sum : p + r = 2 * H)
    (factor : b ∣ H) (step : 4 * r ∣ b + 1) :
    ∃ c j : ℕ, 0 < c ∧ 0 < j ∧ H = b * c ∧ b + 1 = 4 * r * j ∧
      p + 2 * c + r = 8 * c * j * r := by
  obtain ⟨c, hc⟩ := factor
  obtain ⟨j, hj⟩ := step
  have posH : 0 < 2 * H := by rw [← sum]; exact Nat.add_pos_left hp r
  have posC : 0 < b * c := by rw [← hc]; exact Nat.pos_of_mul_pos_left posH
  have posJ : 0 < 4 * r * j := by rw [← hj]; exact Nat.succ_pos _
  refine ⟨c, j, Nat.pos_of_mul_pos_left posC, Nat.pos_of_mul_pos_left posJ, hc, hj, ?_⟩
  calc
    p + 2 * c + r = (p + r) + 2 * c := by ring
    _ = 2 * c * (b + 1) := by rw [sum, hc]; ring
    _ = 8 * c * j * r := by rw [hj]; ring

/-- The ordered prime target follows from the two divisibilities alone and the balance. -/
theorem orderedSplit (prime : p.Prime) (res : p % 4 = 1)
    (sum : p + r = 2 * H) (factor : b ∣ H) (step : 4 * r ∣ b + 1) :
    OrderedTarget p := by
  obtain ⟨c, j, hc, hj, _, hstep, bal⟩ := splitWitness prime.pos sum factor step
  have hr : 0 < r := by
    have pos : 0 < 4 * r * j := by rw [← hstep]; exact Nat.succ_pos _
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  apply (strictIffOrderedTarget prime.pos).mp
  exact ErdosStraus.Order.strictOfPrimeDivisors res prime.eq_one_or_self_of_dvd
    (splitRepair prime.pos hc hr hj bal)

variable {B D F h : ℕ}

/-- Removing a factor congruent to one modulo the shift preserves a positive state. -/
theorem factorStep (hz : 0 < z) (state : V * t = z + p * A)
    (shape : B = 1 + h * V) (factor : A = B * A') :
    p * h * A' < t ∧ V * (t - p * h * A') = z + p * A' := by
  have hsum : V * t = z + p * A' + V * (p * h * A') := by
    rw [state, factor, shape]
    ring
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := V)
    rw [hsum]
    exact Nat.lt_add_of_pos_left (Nat.add_pos_left hz _)
  · rw [Nat.mul_sub, hsum, Nat.add_sub_cancel]

/-- The special choice B = 4z also factors the old free endpoint. -/
theorem fourFactor (hz : 0 < z) (shift : V + 1 = 4 * z)
    (state : V * t = z + p * A) (factor : A = 4 * z * A') :
    t = z * (4 * (t - p * A') - 1) := by
  have shape : 4 * z = 1 + 1 * V := by rw [← shift, one_mul, Nat.add_comm]
  obtain ⟨lt, eq⟩ := factorStep hz state shape factor
  rw [mul_one] at lt eq
  have bal : 4 * z * (t - p * A') = t + z := by
    calc
      _ = V * (t - p * A') + (t - p * A') := by rw [← shift]; ring
      _ = (t - p * A') + p * A' + z := by rw [eq]; ring
      _ = _ := by rw [Nat.sub_add_cancel lt.le]
  rw [Nat.mul_sub, mul_one, show z * (4 * (t - p * A')) = t + z by
    rw [← bal]; ring, Nat.add_sub_cancel]

/-- The whole defect can be cancelled, or a remaining multiplier F can be kept. -/
theorem cancelMultiplier (hD : 0 < D) (factor : A = B * A')
    (common : D ∣ B) (sq : A ∣ D * (F * z ^ 2)) : A' ∣ F * z ^ 2 := by
  obtain ⟨u, hu⟩ := common
  obtain ⟨v, hv⟩ := sq
  refine ⟨u * v, Nat.eq_of_mul_eq_mul_left hD ?_⟩
  rw [hv, factor, hu]
  ring

/-- Removing a multiple of an admissible defect makes the square test exact. -/
theorem factorSquare (hD : 0 < D) (factor : A = B * A')
    (common : D ∣ B) (sq : A ∣ D * z ^ 2) : A' ∣ z ^ 2 := by
  have hs : A ∣ D * (1 * z ^ 2) := by rw [one_mul]; exact sq
  simpa only [one_mul] using cancelMultiplier hD factor common hs

/-- The repair works for every positive admissible multiplier, without a parity hypothesis. -/
theorem factorRepair (hp : 0 < p) (hz : 0 < z) (shift : V + 1 = 4 * z)
    (state : V * t = z + p * A) (shape : B = 1 + h * V) (factor : A = B * A')
    (hD : 0 < D) (common : D ∣ B) (sq : A ∣ D * z ^ 2) :
    Decomposition p (p * z) (p * (t - p * h * A')) (z * (t - p * h * A') / A') := by
  obtain ⟨ht, eq⟩ := factorStep hz state shape factor
  have bal : V * (t - p * h * A') = 1 * z + p * A' := by rw [eq, one_mul]
  simpa only [one_mul] using
    recover hp hz (Nat.sub_pos_of_lt ht) (one_mul p) shift bal
      (shiftUnit shift (Nat.coprime_one_right z)) (factorSquare hD factor common sq)

/-- The arbitrary-multiplier criterion implies the ordered rational target for a prime. -/
theorem orderedFactor (prime : p.Prime) (res : p % 4 = 1)
    (hz : 0 < z) (shift : V + 1 = 4 * z) (state : V * t = z + p * A)
    (shape : B = 1 + h * V) (factor : A = B * A')
    (hD : 0 < D) (common : D ∣ B) (sq : A ∣ D * z ^ 2) : OrderedTarget p := by
  apply (strictIffOrderedTarget prime.pos).mp
  exact ErdosStraus.Order.strictOfPrimeDivisors res prime.eq_one_or_self_of_dvd
    (factorRepair prime.pos hz shift state shape factor hD common sq)

end ErdosStraus.EndpointRepair
