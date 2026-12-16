import UpstreamTarget
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-! # One exact endpoint test for both types

Write p = d * e and R = 4 * t - d. The two choices d = p and d = 1
cover the two denominator patterns. A square divisor together with one
linear divisibility test recovers positive denominators. No existence of
an endpoint is assumed for any other input.
-/

namespace ErdosStraus.UnifiedEndpoint

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p d e t z R A H : ℕ}

/-- Both additive and multiplicative divisibility force the square condition. -/
theorem squareOfPair (sum : A ∣ t + z) (prod : A ∣ t * z) : A ∣ t ^ 2 := by
  apply (Nat.dvd_add_iff_left prod).mpr
  rw [show t ^ 2 + t * z = t * (t + z) by ring]
  exact dvd_mul_of_dvd_right sum _

/-- The original balance gives the shifted equation without division. -/
theorem shifted (shift : R + d = 4 * t)
    (balance : 4 * t * z = d * (t + z) + e * A) :
    R * z = d * t + e * A := by
  apply Nat.add_right_cancel (m := d * z)
  calc
    R * z + d * z = (R + d) * z := by ring
    _ = d * (t + z) + e * A := by rw [shift, balance]
    _ = d * t + e * A + d * z := by ring

/-- A common factor of the shift and t also divides d. -/
theorem shiftUnit (shift : R + d = 4 * t) (unit : t.Coprime d) :
    R.Coprime t := by
  have h : t.gcd R ∣ d := by
    rw [Nat.dvd_add_iff_right (Nat.gcd_dvd_right t R), shift]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left t R) _
  apply Nat.Coprime.symm
  apply Nat.eq_one_of_dvd_one
  rw [← unit.gcd_eq_one]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left t R) h

/-- Cancellation uses the full square divisor, including repeated primes. -/
theorem pairIffSquare (shift : R + d = 4 * t)
    (balance : R * z = d * t + e * A) (unit : R.Coprime t) :
    (A ∣ t + z ∧ A ∣ t * z) ↔ A ∣ t ^ 2 := by
  constructor
  · rintro ⟨sum, prod⟩
    exact squareOfPair sum prod
  · intro sq
    have sum : A ∣ t + z := by
      apply ((unit.pow_right 2).of_dvd_right sq).symm.dvd_of_dvd_mul_left
      have h : R * (t + z) = 4 * t ^ 2 + e * A := by
        calc
          _ = R * t + R * z := by ring
          _ = (R + d) * t + e * A := by rw [balance]; ring
          _ = _ := by rw [shift]; ring
      rw [h]
      exact Nat.dvd_add (dvd_mul_of_dvd_right sq _) (Nat.dvd_mul_left _ _)
    refine ⟨sum, ?_⟩
    apply (Nat.dvd_add_iff_right sq).mpr
    rw [show t ^ 2 + t * z = t * (t + z) by ring]
    exact dvd_mul_of_dvd_right sum _

/-- Eliminate the second coordinate from the positive integral certificate. -/
theorem endpointIff (hd : 0 < d) (ht : 0 < t) (shift : R + d = 4 * t)
    (unit : t.Coprime d) :
    (∃ z : ℕ, 0 < z ∧ 4 * t * z = d * (t + z) + e * A ∧
      A ∣ t + z ∧ A ∣ t * z) ↔ (A ∣ t ^ 2 ∧ R ∣ d * t + e * A) := by
  constructor
  · rintro ⟨z, _, h, hs, ht'⟩
    exact ⟨squareOfPair hs ht', z, (shifted shift h).symm⟩
  · rintro ⟨sq, z, h⟩
    have pos : 0 < d * t + e * A := Nat.add_pos_left (Nat.mul_pos hd ht) _
    refine ⟨z, Nat.pos_of_mul_pos_left (h ▸ pos), ?_,
      (pairIffSquare shift h.symm (shiftUnit shift unit)).mpr sq⟩
    rw [← shift, Nat.add_mul, ← h]
    ring

/-- A normalized product gives the cleared equation for the three denominators. -/
theorem cleared (split : d * e = p) (prod : A * H = t * z)
    (balance : 4 * t * z = d * (t + z) + e * A) :
    4 * (e * t) * (e * z) * (d * H) =
      p * ((e * t) * (e * z) + (e * t) * (d * H) + (e * z) * (d * H)) := by
  calc
    _ = (4 * t * z) * (d * e ^ 2 * H) := by ring
    _ = d ^ 2 * e ^ 2 * H * (t + z) + d * e ^ 3 * (A * H) := by
      rw [balance]
      ring
    _ = _ := by rw [prod, ← split]; ring

/-- Positive witnesses at either endpoint yield the same decomposition predicate. -/
theorem recover (hp : 0 < p) (ht : 0 < t) (hz : 0 < z)
    (split : d * e = p) (shift : R + d = 4 * t)
    (balance : R * z = d * t + e * A) (unit : R.Coprime t) (sq : A ∣ t ^ 2) :
    Decomposition p (e * t) (e * z) (d * (t * z / A)) := by
  have hde : 0 < d * e := split.symm ▸ hp
  have hd := Nat.pos_of_mul_pos_right hde
  have he := Nat.pos_of_mul_pos_left hde
  have prod := Nat.mul_div_cancel' ((pairIffSquare shift balance unit).mpr sq).2
  have hH : 0 < t * z / A :=
    Nat.pos_of_mul_pos_left (prod.symm ▸ Nat.mul_pos ht hz)
  refine ⟨Nat.mul_pos he ht, Nat.mul_pos he hz, Nat.mul_pos hd hH, ?_⟩
  apply cleared split prod
  rw [← shift, Nat.add_mul, balance]
  ring

/-- No z or H needs to be supplied. Both are recovered by exact natural division. -/
theorem fromTest (hp : 0 < p) (ht : 0 < t) (split : d * e = p)
    (bound : d < 4 * t) (unit : t.Coprime d) (sq : A ∣ t ^ 2)
    (test : 4 * t - d ∣ d * t + e * A) :
    let z := (d * t + e * A) / (4 * t - d)
    Decomposition p (e * t) (e * z) (d * (t * z / A)) := by
  have hd : 0 < d := Nat.pos_of_mul_pos_right (split.symm ▸ hp)
  have pos : 0 < d * t + e * A := Nat.add_pos_left (Nat.mul_pos hd ht) _
  have eq := Nat.mul_div_cancel' test
  have shift := Nat.sub_add_cancel bound.le
  exact recover hp ht (Nat.pos_of_mul_pos_left (eq.symm ▸ pos))
    split shift eq (shiftUnit shift unit) sq

/-- The ordered target allows endpoints of any size that are coprime to d. -/
theorem orderedUnitOfTest (prime : p.Prime) (res : p % 4 = 1)
    (ht : 0 < t) (unit : t.Coprime d) (split : d * e = p)
    (bound : d < 4 * t) (sq : A ∣ t ^ 2)
    (test : 4 * t - d ∣ d * t + e * A) : OrderedTarget p := by
  apply (strictIffOrderedTarget prime.pos).mp
  exact ErdosStraus.Order.strictOfPrimeDivisors res prime.eq_one_or_self_of_dvd
    (fromTest prime.pos ht split bound unit sq test)

/-- A positive endpoint below p automatically satisfies the coprimality condition. -/
theorem orderedOfTest (prime : p.Prime) (res : p % 4 = 1)
    (ht : 0 < t) (small : t < p) (split : d * e = p)
    (bound : d < 4 * t) (sq : A ∣ t ^ 2)
    (test : 4 * t - d ∣ d * t + e * A) : OrderedTarget p := by
  have unit : t.Coprime d := by
    have cop : p.Coprime t := prime.coprime_iff_not_dvd.mpr
      (fun h => (Nat.not_le_of_lt small) (Nat.le_of_dvd ht h))
    exact cop.symm.of_dvd_right ⟨e, split.symm⟩
  exact orderedUnitOfTest prime res ht unit split bound sq test

end ErdosStraus.UnifiedEndpoint
