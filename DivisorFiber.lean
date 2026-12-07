import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Combinatorics.Additive.CauchyDavenport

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
