import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import NormGluing
import SquarePeriod

/-! # Signed ratios at a fixed first denominator

The product condition accounts for actual occurrences. A prime may be used
on either side or skipped. The odd exponent selects a set on which inversion
has only one possible fixed point.
-/

namespace ErdosStraus.SignedRatios

open ErdosStraus.Universal

/-- A factor pair with unused occurrences allowed. -/
def Hit (q H : ℕ) : Prop :=
  ∃ x y : ℕ, x*y ∣ H ∧ q ∣ x+y

/-- A hit on any subfactor of the available integer gives denominators. -/
theorem fromHit {p A q H : ℕ} (hp : 0 < p) (step : 4*A = p+q)
    (budget : H ∣ p*A) (hit : Hit q H) : ∃ y z, Decomposition p A y z := by
  obtain ⟨x, y, factors, sum⟩ := hit
  have both := factors.trans budget
  exact ⟨_, _, Norm.fromDivisorPair hp (by omega) step
    ((Nat.dvd_mul_right x y).trans both) ((Nat.dvd_mul_left y x).trans both) sum⟩

/-- Cancelling the first term leaves a two-term fraction. -/
private theorem remainder {p A q y z : ℕ} (step : 4*A = p+q)
    (h : Decomposition p A y z) : q*y*z = p*A*(y+z) := by
  apply Nat.add_left_cancel (n := p*y*z)
  calc
    _ = 4*A*y*z := by rw [step]; ring
    _ = _ := by rw [h.2.2.2]; ring

/-- Dividing the last two denominators by their gcd recovers a pair whose
product divides the available integer, even if the shift is composite. -/
theorem hitOfFraction {N q y z : ℕ} (hy : 0 < y) (unit : q.Coprime N)
    (reduced : q*y*z = N*(y+z)) : Hit q N := by
  obtain ⟨d, a, b, hd, cop, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left z hy)
  have split : a*b*(q*d) = N*(a+b) := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      _ = q*(a*d)*(b*d) := by ring
      _ = _ := by rw [reduced]; ring
  have primitive : (a*b).Coprime (a+b) :=
    (Nat.coprime_self_add_right.mpr cop).mul_left
      (Nat.coprime_add_self_right.mpr cop.symm)
  refine ⟨a, b, primitive.dvd_of_dvd_mul_right ?_, unit.dvd_of_dvd_mul_left ?_⟩
  · exact ⟨q*d, split.symm⟩
  · exact ⟨a*b*d, by rw [← split]; ring⟩

/-- Distinct residue ratios, with all factorizations that give the same
residue counted once. The exponent can be any odd positive integer. -/
noncomputable def ratios (q H k : ℕ) [NeZero q] : Finset (ZMod q)ˣ := by
  classical
  exact Finset.univ.filter fun r =>
    r^(2*k+1) = -1 ∧ ∃ x y : ℕ, x*y ∣ H ∧ (r : ZMod q) * y = x

variable {q H k : ℕ} [NeZero q]

theorem memRatios (r : (ZMod q)ˣ) :
    r ∈ ratios q H k ↔
      r^(2*k+1) = -1 ∧ ∃ x y : ℕ, x*y ∣ H ∧ (r : ZMod q) * y = x := by
  classical
  simp [ratios]

/-- Swapping the two factors inverts their ratio without changing the budget. -/
theorem inverseMem {r : (ZMod q)ˣ} (h : r ∈ ratios q H k) :
    r⁻¹ ∈ ratios q H k := by
  obtain ⟨power, x, y, factors, eqn⟩ := (memRatios _).mp h
  refine (memRatios _).mpr ⟨?_, y, x, by rwa [mul_comm], ?_⟩
  · rw [inv_pow, power]
    simp
  · rw [← eqn, ← mul_assoc, Units.inv_mul, one_mul]

/-- A hit is equivalent to an odd count after the odd-power filter, even
when the full unit group has many elements of order two. -/
theorem oddRatiosIffHit (q H k : ℕ) [NeZero q] :
    Odd (ratios q H k).card ↔ Hit q H := by
  have fixed (r : (ZMod q)ˣ) (hr : r ∈ ratios q H k) : r⁻¹ = r ↔ r = -1 := by
    constructor
    · intro eqn
      have square : r^2 = 1 := by
        rw [pow_two]
        exact (congrArg (fun t => t*r) eqn.symm).trans (inv_mul_cancel r)
      have power := ((memRatios _).mp hr).1
      simpa only [pow_succ, pow_mul, square, one_pow, one_mul] using power
    · rintro rfl
      simp
  rw [SquarePeriod.oddCardIffFixedMem _ Inv.inv (-1) (fun _ => inverseMem)
    (fun r _ => inv_inv r) fixed, memRatios]
  have power : (-1 : (ZMod q)ˣ)^(2*k+1) = -1 := by simp [pow_succ, pow_mul]
  rw [and_iff_right power]
  unfold Hit
  refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  rw [Units.val_neg, Units.val_one, neg_one_mul, neg_eq_iff_add_eq_zero, add_comm]

/-- Taking all factors of pA gives an exact test for a completion of A. -/
theorem oddRatiosIffCompletion {p A q : ℕ} [NeZero q] (hp : 0 < p)
    (step : 4*A = p+q) (unit : q.Coprime (p*A)) (k : ℕ) :
    Odd (ratios q (p*A) k).card ↔ ∃ y z, Decomposition p A y z := by
  rw [oddRatiosIffHit]
  exact ⟨fromHit hp step dvd_rfl,
    fun ⟨_, _, h⟩ => hitOfFraction h.2.1 unit (remainder step h)⟩

/-- Restricting the available integer to A detects precisely the completions
in which both remaining denominators are multiples of p. -/
theorem oddRatiosIffBothMultiples {p A q : ℕ} [NeZero q] (hp : 0 < p)
    (step : 4*A = p+q) (unit : q.Coprime A) (k : ℕ) :
    Odd (ratios q A k).card ↔ ∃ y z, Decomposition p A (p*y) (p*z) := by
  rw [oddRatiosIffHit]
  constructor
  · rintro ⟨a, b, factors, sum⟩
    have da := (Nat.dvd_mul_right a b).trans factors
    have db := (Nat.dvd_mul_left b a).trans factors
    have h := Norm.fromDivisorPair hp (by omega) step
      (da.trans (Nat.dvd_mul_left A p)) (db.trans (Nat.dvd_mul_left A p)) sum
    rw [Nat.mul_div_assoc p da, Nat.mul_div_assoc p db, mul_assoc, mul_assoc p] at h
    exact ⟨_, _, h⟩
  · rintro ⟨y, z, h⟩
    apply hitOfFraction (z := z) (Nat.pos_of_mul_pos_left h.2.1) unit
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hp)
    calc
      _ = q*(p*y)*(p*z) := by ring
      _ = p*A*(p*y+p*z) := remainder step h
      _ = _ := by ring

/-- Any set of ratios made from H, including a set with arbitrary omissions,
has at most as many elements as the square of H has positive divisors.
Multiplying by H sends x/y to the actual divisor x²z when H = xyz. -/
theorem ratioCardBound {H q : ℕ} (positive : 0 < H) (unit : H.Coprime q)
    (s : Finset (ZMod q)ˣ)
    (actual : ∀ r ∈ s, ∃ x y : ℕ, x*y ∣ H ∧ (r : ZMod q) * y = x) :
    s.card ≤ (H^2).divisors.card := by
  classical
  let f := fun r : (ZMod q)ˣ => (r : ZMod q) * H
  have injective : Function.Injective f := by
    intro r t eqn
    let u := ZMod.unitOfCoprime H unit
    have eq : r*u = t*u := by
      apply Units.ext
      simpa only [Units.val_mul, u, ZMod.coe_unitOfCoprime] using eqn
    exact mul_right_cancel eq
  let cast := fun d : ℕ => (d : ZMod q)
  apply le_trans (b := ((H^2).divisors.image cast).card) _ Finset.card_image_le
  apply Finset.card_le_card_of_injOn f _ injective.injOn
  intro r hr
  obtain ⟨x, y, ⟨z, product⟩, eqn⟩ := actual r hr
  refine Finset.mem_image.mpr ⟨x^2*z, Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩
  · exact ⟨y^2*z, by rw [product]; ring⟩
  · change ((x^2*z : ℕ) : ZMod q) = (r : ZMod q)*H
    rw [product, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul]
    calc
      _ = (x : ZMod q) * (x * z) := by ring
      _ = _ := by rw [← eqn]; ring

end ErdosStraus.SignedRatios
