import RatioGluing
import Mathlib.FieldTheory.Finite.Basic

/-! # Detecting the negative lift from binary supports

The rows may share occurrences. Parity is combined across rows only to
select a successful row. The returned ratio uses that row's stock alone.
-/

namespace ErdosStraus.ParitySupport

open ErdosStraus.RatioGluing ErdosStraus.SignedRatios ErdosStraus.DualTable
  ErdosStraus.Universal

variable {ι J G C : Type*} [CommGroup G] [CommGroup C]

private theorem exponentSum (rows : Finset J) (e : J → ℤ) (a : C) :
    (∏ j ∈ rows, a ^ e j) = a ^ (∑ j ∈ rows, e j) := by
  classical
  induction rows using Finset.induction_on with
  | empty => simp
  | @insert j rows fresh ih =>
    rw [Finset.prod_insert fresh, Finset.sum_insert fresh, ih, zpow_add]

private theorem signPower {a : C} (sq : a ^ 2 = 1) (z : ℤ) :
    a ^ z = a ^ (z % 2) := by
  calc
    a ^ z = a ^ (z % 2 + 2 * (z / 2)) := congrArg (fun n : ℤ => a ^ n) (by omega)
    _ = _ := by rw [zpow_add, zpow_mul, zpow_ofNat, sq, one_zpow, mul_one]

variable [Fintype ι] [DecidableEq ι]

/-- The indicator of the symmetric difference, computed from signed
exponents. In particular, -1 and +1 contribute the same bit. -/
def XorSupport (rows : Finset J) (e : J → ι → ℤ) (mask : Finset ι) : Prop :=
  ∀ i, (∑ j ∈ rows, e j i) % 2 = if i ∈ mask then 1 else 0

/-- The product of the signs of the rows is the sign of the binary sum
of their supports. This calculation does not spend any factor. -/
theorem characterProduct (χ : G →* C) (g : ι → G)
    (sq : ∀ i, χ (g i) ^ 2 = 1) (rows : Finset J) (e : J → ι → ℤ)
    (mask : Finset ι) (parity : XorSupport rows e mask) :
    (∏ j ∈ rows, χ (∏ i, (g i) ^ e j i)) = ∏ i ∈ mask, χ (g i) := by
  simp only [map_prod, map_zpow]
  rw [Finset.prod_comm]
  calc
    _ = ∏ i, if i ∈ mask then χ (g i) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [exponentSum, signPower (sq i), parity i]
      split <;> simp
    _ = _ := by
      rw [← Finset.prod_filter]
      have equal : Finset.univ.filter (fun i => i ∈ mask) = mask := by ext; simp
      rw [equal]

/-- If each row projects to the identity modulo the two possible lifts,
any binary combination of negative sign detects a target in an original row. -/
theorem targetRow (χ : G →* C) (g : ι → G) (τ : G)
    (sq : ∀ i, χ (g i) ^ 2 = 1) (rows : Finset J) (e : J → ι → ℤ)
    (lifts : ∀ j ∈ rows, (∏ i, (g i) ^ e j i) = 1 ∨ (∏ i, (g i) ^ e j i) = τ)
    (mask : Finset ι) (parity : XorSupport rows e mask)
    (negative : (∏ i ∈ mask, χ (g i)) ≠ 1) :
    ∃ j ∈ rows, (∏ i, (g i) ^ e j i) = τ := by
  by_contra absent
  apply negative
  rw [← characterProduct χ g sq rows e mask parity]
  refine Finset.prod_eq_one fun j hj => ?_
  rw [(lifts j hj).resolve_right (fun hit => absent ⟨j, hj, hit⟩), map_one]

/-- The entire binary span is sign-positive exactly when the original
list misses the target. A single successful row already witnesses the
reverse implication. No representation from a larger stock is inferred. -/
theorem negativeMaskIffRow (χ : G →* C) (g : ι → G) (τ : G)
    (separate : χ τ ≠ 1) (sq : ∀ i, χ (g i) ^ 2 = 1)
    (rows : Finset J) (e : J → ι → ℤ)
    (lifts : ∀ j ∈ rows, (∏ i, (g i) ^ e j i) = 1 ∨ (∏ i, (g i) ^ e j i) = τ) :
    (∃ r ⊆ rows, ∃ mask : Finset ι, XorSupport r e mask ∧
      (∏ i ∈ mask, χ (g i)) ≠ 1) ↔ ∃ j ∈ rows, (∏ i, (g i) ^ e j i) = τ := by
  classical
  constructor
  · rintro ⟨r, sub, mask, parity, neg⟩
    obtain ⟨j, hj, goal⟩ := targetRow χ g τ sq r e (fun j hj => lifts j (sub hj))
      mask parity neg
    exact ⟨j, sub hj, goal⟩
  · rintro ⟨j, hj, goal⟩
    let mask := Finset.univ.filter (fun i => e j i % 2 = 1)
    have parity : XorSupport {j} e mask := by
      intro i
      simp only [Finset.sum_singleton, mask, Finset.mem_filter, Finset.mem_univ, true_and]
      split <;> omega
    refine ⟨{j}, Finset.singleton_subset_iff.mpr hj, mask, parity, ?_⟩
    rw [← characterProduct χ g sq {j} e mask parity, Finset.prod_singleton, goal]
    exact separate

variable {t N : ℕ}

private theorem occurrence (g : (ZMod t)ˣ) (n : ℕ) (image : (g : ZMod t) = n)
    (e : ℤ) (bound : -1 ≤ e ∧ e ≤ 1) : Actual n (g ^ e) := by
  rcases (show e = -1 ∨ e = 0 ∨ e = 1 by omega) with rfl | rfl | rfl
  · refine ⟨1, n, by simp, ?_⟩
    rw [zpow_neg_one, ← image, Units.inv_mul, Nat.cast_one]
  · exact ⟨1, 1, by simp, by simp⟩
  · exact ⟨n, 1, by simp, by simp [image]⟩

/-- Each occurrence is charged once even when distinct indices carry
the same integer. Numerators and denominators are built on this row only. -/
theorem actualRow (n : ι → ℕ) (g : ι → (ZMod t)ˣ)
    (image : ∀ i, (g i : ZMod t) = n i) (e : ι → ℤ)
    (bound : ∀ i, -1 ≤ e i ∧ e i ≤ 1) (stock : (∏ i, n i) ∣ N) :
    Actual N (∏ i, (g i) ^ e i) := by
  have build (s : Finset ι) : Actual (∏ i ∈ s, n i) (∏ i ∈ s, (g i) ^ e i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨1, 1, by simp, by simp⟩
    | @insert i s fresh ih =>
      rw [Finset.prod_insert fresh, Finset.prod_insert fresh]
      exact actualMul (occurrence _ _ (image i) _ (bound i)) ih
  obtain ⟨u, v, budget, eqn⟩ := build Finset.univ
  exact ⟨u, v, budget.trans stock, eqn⟩

/-- For prime t, squaring forgets exactly the two signs. -/
theorem liftsOfSquare [Fact t.Prime] (x : (ZMod t)ˣ) (h : x ^ 2 = 1) :
    x = 1 ∨ x = -1 := by
  have h' : (x : ZMod t) ^ 2 = 1 := by
    simpa using congrArg Units.val h
  rcases sq_eq_one_iff.mp h' with pos | neg
  · exact Or.inl (Units.ext pos)
  · exact Or.inr (Units.ext neg)

/-- Euler's sign test on the XOR support gives an actual factor pair
on the original table. The marker can be a singleton nonsquare. -/
theorem hitOfXor [Fact t.Prime] (ht : t % 4 = 3)
    (n : ι → ℕ) (g : ι → (ZMod t)ˣ) (image : ∀ i, (g i : ZMod t) = n i)
    (stock : (∏ i, n i) ∣ N) (rows : Finset J) (e : J → ι → ℤ)
    (bound : ∀ j ∈ rows, ∀ i, -1 ≤ e j i ∧ e j i ≤ 1)
    (projected : ∀ j ∈ rows, (∏ i, (g i) ^ e j i) ^ 2 = 1)
    (mask : Finset ι) (parity : XorSupport rows e mask)
    (negative : (∏ i ∈ mask, g i ^ ((t - 1) / 2)) ≠ 1) :
    Hit t N := by
  let χ : (ZMod t)ˣ →* (ZMod t)ˣ := powMonoidHom ((t - 1) / 2)
  have sq (i : ι) : χ (g i) ^ 2 = 1 := by
    change (g i ^ ((t - 1) / 2)) ^ 2 = 1
    rw [← pow_mul, show (t - 1) / 2 * 2 = t - 1 by omega]
    exact ZMod.units_pow_card_sub_one_eq_one _ _
  obtain ⟨j, hj, row⟩ := targetRow χ g (-1) sq rows e
    (fun j hj => liftsOfSquare _ (projected j hj)) mask parity negative
  have witness := actualRow n g image (e j) (bound j hj) stock
  rw [row] at witness
  obtain ⟨u, v, budget, ratio⟩ := witness
  refine ⟨u, v, budget, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← ratio, Units.val_neg, Units.val_one,
    neg_one_mul, neg_add_cancel]

/-- The same row yields three denominators for either quarter coordinate. -/
theorem completionOfXor [Fact t.Prime] (ht : t % 4 = 3)
    {p d : ℕ} (hp : 0 < p) (hN : 0 < N) (unit : t.Coprime d)
    (table : 4*N = d^2 + p*t) (integral : d^2 ∣ p*N)
    (n : ι → ℕ) (g : ι → (ZMod t)ˣ) (image : ∀ i, (g i : ZMod t) = n i)
    (stock : (∏ i, n i) ∣ N) (rows : Finset J) (e : J → ι → ℤ)
    (bound : ∀ j ∈ rows, ∀ i, -1 ≤ e j i ∧ e j i ≤ 1)
    (projected : ∀ j ∈ rows, (∏ i, (g i) ^ e j i) ^ 2 = 1)
    (mask : Finset ι) (parity : XorSupport rows e mask)
    (negative : (∏ i ∈ mask, g i ^ ((t - 1) / 2)) ≠ 1) :
    ∃ y z, Decomposition p (p*N/d^2) y z :=
  (rootIffCompletion hp hN unit table integral).mp <|
    (hitIffRoot hN unit table).mp <|
      hitOfXor ht n g image stock rows e bound projected mask parity negative

end ErdosStraus.ParitySupport
