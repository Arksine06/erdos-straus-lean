import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import UniversalGlue

/-! # Lifting divisor choices through a reduction map

Each slot has its own menu of actual factors. Dividing each option by
one reference option identifies the reachable part of a fiber. No
reference factor is required to reduce to the identity.
-/

namespace ErdosStraus.DivisorFiber

open scoped BigOperators Pointwise

variable {ι G Q : Type*} [Fintype ι] [CommGroup G] [CommGroup Q]
variable {κ : ι → Type*}

/-- Normalized choices covering the kernel lift every target with the
specified reduction. The same choice in each slot supplies its actual factor. -/
theorem liftByChoices (π : G →* Q) (factor : (i : ι) → κ i → G)
    (base : (i : ι) → κ i) (free target : G)
    (cover : ∀ h ∈ π.ker, ∃ pick : (i : ι) → κ i,
      (∏ i, factor i (pick i) / factor i (base i)) = h)
    (reduction : π target = π (free * ∏ i, factor i (base i))) :
    ∃ pick : (i : ι) → κ i, free * ∏ i, factor i (pick i) = target := by
  let reference := free * ∏ i, factor i (base i)
  have inKernel : target / reference ∈ π.ker := by
    change π (target / reference) = 1
    rw [map_div, show π target = π reference from reduction]
    simp
  obtain ⟨pick, chosen⟩ := cover _ inKernel
  refine ⟨pick, ?_⟩
  calc
    free * ∏ i, factor i (pick i) =
        reference * ∏ i, factor i (pick i) / factor i (base i) := by
          rw [Finset.prod_div_distrib]
          dsimp only [reference]
          simp [div_eq_mul_inv, mul_assoc, mul_comm]
    _ = target := by
      rw [chosen]
      simp [div_eq_mul_inv, mul_left_comm]

/-- With a finite natural-number budget for each slot, the lifted residue
is attained by a divisor of the original integer. Stocks can share prime
factors because the budget bounds their entire product with multiplicity. -/
theorem divisorInFiber {m A freeNat : ℕ} (π : (ZMod m)ˣ →* Q)
    (stock : ι → ℕ) (donor : (i : ι) → κ i → ℕ)
    (unit : (i : ι) → κ i → (ZMod m)ˣ) (base : (i : ι) → κ i)
    (free target : (ZMod m)ˣ)
    (available : ∀ i j, donor i j ∣ stock i) (budget : freeNat * ∏ i, stock i ∣ A)
    (residue : ∀ i j, (donor i j : ZMod m) = (unit i j : ZMod m))
    (freeResidue : (freeNat : ZMod m) = (free : ZMod m))
    (cover : ∀ h ∈ π.ker, ∃ pick : (i : ι) → κ i,
      (∏ i, unit i (pick i) / unit i (base i)) = h)
    (reduction : π target = π (free * ∏ i, unit i (base i))) :
    ∃ d : ℕ, d ∣ A ∧ (d : ZMod m) = (target : ZMod m) := by
  obtain ⟨pick, hit⟩ := liftByChoices π unit base free target cover reduction
  refine ⟨freeNat * ∏ i, donor i (pick i), ?_, ?_⟩
  · exact (Nat.mul_dvd_mul_left freeNat
      (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => available i (pick i))).trans budget
  · simpa only [Nat.cast_mul, Nat.cast_prod, freeResidue, residue, Units.val_mul,
      Units.coe_prod] using congrArg Units.val hit

/-- Sums of independent digit menus, with one choice from each menu. -/
def digitSums {p : ℕ} : List (Finset (ZMod p)) → Finset (ZMod p)
  | [] => {0}
  | s :: rest => s + digitSums rest

/-- Each three-element menu contributes two more attainable digits until
all classes modulo the prime are represented. Menus may vary across slots. -/
theorem threeChoiceGrowth {p : ℕ} (hp : p.Prime) (menus : List (Finset (ZMod p)))
    (three : ∀ s ∈ menus, s.card = 3) :
    min p (1 + 2 * menus.length) ≤ (digitSums menus).card := by
  induction menus with
  | nil => simp [digitSums]
  | cons s rest ih =>
    have first := three s (by simp)
    have tail := ih (fun t ht => three t (by simp [ht]))
    have tailPos : 0 < (digitSums rest).card := by have := hp.pos; omega
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    have step := ZMod.cauchy_davenport hp hs (Finset.card_pos.mp tailPos)
    simp only [digitSums, List.length_cons]
    omega

/-- The size threshold suffices to hit every digit of this fiber. -/
theorem allDigits {p : ℕ} (hp : p.Prime) (menus : List (Finset (ZMod p)))
    (three : ∀ s ∈ menus, s.card = 3) (enough : p ≤ 1 + 2 * menus.length) :
    ∀ t : ZMod p, t ∈ digitSums menus := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have bound := threeChoiceGrowth hp menus three
  rw [min_eq_left enough] at bound
  have cap := (digitSums menus).card_le_univ
  have full : digitSums menus = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [ZMod.card] at cap ⊢
    omega)
  simp [full]

end ErdosStraus.DivisorFiber

namespace ErdosStraus.PeriodLift

open ErdosStraus.Universal

/-- The period identity holds over the integers, also for a composite
enlarged modulus Q = 2783 k. -/
theorem armIdentity {p n Q h x : ℤ}
    (factor : p + 768 * n = Q * h) (step : 4 * x = p + Q) :
    4 * (x + 192 * n) = Q * (h + 1) := by
  linear_combination factor + step

/-- The chosen factor and its complement multiply to the first denominator
squared. Their two sums with that denominator have explicit quotients by Q. -/
theorem armProducts {n j Q t : ℕ} (period : j + 8 = Q * t) :
    (192 * n) * (3 * n * j ^ 2) = (24 * n * j) ^ 2 ∧
    24 * n * j + 192 * n = Q * (24 * n * t) ∧
    24 * n * j + 3 * n * j ^ 2 = Q * (3 * n * j * t) := by
  refine ⟨by ring, ?_, ?_⟩
  · calc
      _ = (24 * n) * (j + 8) := by ring
      _ = _ := by rw [period]; ring
  · calc
      _ = (3 * n * j) * (j + 8) := by ring
      _ = _ := by rw [period]; ring

/-- One period supplies both remaining denominators in positive integers. -/
theorem fromPeriod {p n j Q t : ℕ} (hp : 0 < p) (hn : 0 < n) (hj : 0 < j) (ht : 0 < t)
    (step : 4 * (24 * n * j) = p + Q) (period : j + 8 = Q * t) :
    Decomposition p (24 * n * j) (24 * p * n * t) (3 * p * n * j * t) := by
  let x := 24 * n * j
  let y := 24 * p * n * t
  let z := 3 * p * n * j * t
  have split : Q * (y * z) = p * x * (y + z) := by
    calc
      _ = (72 * p ^ 2 * n ^ 2 * j * t) * (Q * t) := by dsimp [y, z]; ring
      _ = _ := by rw [← period]; dsimp [x, y, z]; ring
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  change 4 * x * y * z = p * (x * y + x * z + y * z)
  calc
    _ = (4 * x) * (y * z) := by ring
    _ = (p + Q) * (y * z) := by rw [show 4 * x = p + Q from step]
    _ = _ := by rw [add_mul, split]; ring

/-- The original input and the modulus sum to a positive multiple of 96 n. -/
theorem complementaryStep {p n Q h t : ℕ} (hp : 0 < p)
    (factor : p + 768 * n = Q * h) (period : h + 1 = 96 * n * t) :
    ∃ j : ℕ, 0 < j ∧ j + 8 = Q * t ∧ 96 * n * j = p + Q := by
  have scaled : p + Q + 768 * n = 96 * n * (Q * t) := by
    calc
      _ = Q * h + Q := by omega
      _ = Q * (h + 1) := by ring
      _ = _ := by rw [period]; ring
  have large : 8 < Q * t := by
    by_contra! small
    have bound := Nat.mul_le_mul_left (96 * n) small
    have cap : 96 * n * 8 = 768 * n := by ring
    omega
  let j := Q * t - 8
  have positiveJ : 0 < j := by dsimp [j]; omega
  have lift : j + 8 = Q * t := by dsimp [j]; omega
  have expand : 96 * n * (j + 8) = 96 * n * j + 768 * n := by ring
  rw [← lift, expand] at scaled
  exact ⟨j, positiveJ, lift, by omega⟩

/-- A positive input and a complementary factor h with h+1 = 96 n t
already force the positive first denominator. Taking Q = 2783 k gives
the enlarged-modulus construction at the original input. -/
theorem fromComplementaryPeriod {p n Q h t : ℕ} (hp : 0 < p)
    (factor : p + 768 * n = Q * h) (period : h + 1 = 96 * n * t) :
    ∃ j : ℕ, j + 8 = Q * t ∧
      Decomposition p (24 * n * j) (24 * p * n * t) (3 * p * n * j * t) := by
  obtain ⟨j, positiveJ, lift, multiple⟩ := complementaryStep hp factor period
  have step : 4 * (24 * n * j) = p + Q := by
    calc
      _ = 96 * n * j := by ring
      _ = _ := multiple
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at period)
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at period)
  exact ⟨j, lift, fromPeriod hp hn positiveJ ht step lift⟩

/-- Each successful table index divides p+2783k, and its complementary
factor k is at most the available integer divided by the minimum hit. -/
theorem complementaryHeight {p n k h t : ℕ} (hp : 0 < p)
    (factor : p + 768 * n = 2783 * k * h) (period : h + 1 = 96 * n * t) :
    96 * n ∣ p + 2783 * k ∧
      k * (96 * n - 1) ≤ (p + 768 * n) / 2783 := by
  obtain ⟨j, _, _, multiple⟩ := complementaryStep hp factor period
  refine ⟨⟨j, multiple.symm⟩, ?_⟩
  have ht : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at period)
  have small := Nat.mul_le_mul_left (96 * n) ht
  have lower : 96 * n - 1 ≤ h := by omega
  rw [factor, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.mul_le_mul_left k lower

end ErdosStraus.PeriodLift
