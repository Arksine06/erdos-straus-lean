import Std

/-!
# Pointwise obstructions from squares modulo a fixed prime

The two surviving progressions of the double-negative branch are nonsquares
modulo both 11 and 23. We use the definition by existence of a square root.
There is no reliance on a library for Jacobi symbols or quadratic reciprocity.
The factor lemma works for every positive modulus and for any supplied list
of actual factors, retaining multiplicities.
-/

namespace ErdosStraus.Character

def SquareMod (q a : Nat) : Prop := ∃ x : Nat, (x * x) % q = a % q

theorem boundedRoot {q a : Nat} (hq : 0 < q) :
    SquareMod q a ↔ ∃ t : Fin q, (t.val * t.val) % q = a % q := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x % q, Nat.mod_lt _ hq⟩, (Nat.mul_mod x x q).symm.trans hx⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.val, ht⟩

theorem squareModMul {q a b : Nat} (ha : SquareMod q a) (hb : SquareMod q b) :
    SquareMod q (a * b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  refine ⟨x * y, ?_⟩
  have reorder : (x * y) * (x * y) = (x * x) * (y * y) := by ac_rfl
  rw [reorder, Nat.mul_mod (x * x) (y * y), hx, hy, ← Nat.mul_mod]

abbrev factorProduct (factors : List Nat) : Nat := factors.foldr (· * ·) 1

theorem squareModProd {q : Nat} (factors : List Nat)
    (hs : ∀ a ∈ factors, SquareMod q a) : SquareMod q (factorProduct factors) := by
  induction factors with
  | nil => exact ⟨1, rfl⟩
  | cons a tail ih =>
    exact squareModMul (hs a (by simp)) (ih (fun b hb => hs b (by simp [hb])))

/-- Any factorization of a nonsquare contains an actual nonsquare factor. -/
theorem existsNonSquareFactor {q : Nat} (hq : 0 < q) (factors : List Nat)
    (h : ¬ SquareMod q (factorProduct factors)) : ∃ a ∈ factors, ¬ SquareMod q a := by
  induction factors with
  | nil => exact False.elim (h ⟨1, rfl⟩)
  | cons a tail ih =>
    letI : Decidable (SquareMod q a) := decidable_of_iff _ (boundedRoot hq).symm
    by_cases ha : SquareMod q a
    · have htail : ¬ SquareMod q (factorProduct tail) := fun ht => h (squareModMul ha ht)
      obtain ⟨b, hb, hn⟩ := ih htail
      exact ⟨b, by simp [hb], hn⟩
    · exact ⟨a, by simp, ha⟩

private theorem nonsquare11 {p : Nat} (hr : p % 11 = 2) : ¬ SquareMod 11 p := by
  intro h
  obtain ⟨x, hx⟩ := (boundedRoot (by decide : 0 < 11)).mp h
  have table : ∀ t : Fin 11, (t.val * t.val) % 11 ≠ 2 := by decide
  exact table x (hx.trans hr)

private theorem nonsquare23 {p : Nat} (hr : p % 23 = 14) : ¬ SquareMod 23 p := by
  intro h
  obtain ⟨x, hx⟩ := (boundedRoot (by decide : 0 < 23)).mp h
  have table : ∀ t : Fin 23, (t.val * t.val) % 23 ≠ 14 := by decide
  exact table x (hx.trans hr)

/-- Both obstructions hold at the same input in either surviving progression. -/
theorem doubleNegativeRows (p : Nat)
    (hr : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921) :
    ¬ SquareMod 11 p ∧ ¬ SquareMod 23 p := by
  constructor
  · apply nonsquare11
    rw [← Nat.mod_mod_of_dvd p (by decide : 11 ∣ 3149546400)]
    rcases hr with hr | hr <;> rw [hr] <;> decide
  · apply nonsquare23
    rw [← Nat.mod_mod_of_dvd p (by decide : 23 ∣ 3149546400)]
    rcases hr with hr | hr <;> rw [hr] <;> decide

/-- One of the two donors has exactly one factor of 23. Both are divisible by
23, but their difference is 24 * 23 * p and 23 does not divide p. -/
theorem exact23InOneDonor (p : Nat) (hr : p % 23 = 14) :
    (23 ∣ 17^2 * p + 2 ∧ ¬ 529 ∣ 17^2 * p + 2) ∨
    (23 ∣ 29^2 * p + 2 ∧ ¬ 529 ∣ 29^2 * p + 2) := by
  have hp := Nat.mod_add_div p 23
  rw [hr] at hp
  have h17 : 23 ∣ 289 * p + 2 := ⟨289 * (p / 23) + 176, by omega⟩
  have h29 : 23 ∣ 841 * p + 2 := ⟨841 * (p / 23) + 512, by omega⟩
  by_cases h : 529 ∣ 289 * p + 2
  · refine Or.inr ⟨h29, ?_⟩
    change ¬ 529 ∣ 841 * p + 2
    obtain ⟨u, hu⟩ := h
    rintro ⟨v, hv⟩
    have same : 23 * v = 23 * u + 24 * p := by omega
    have gap : 23 * v = 23 * (u + 24 * (p / 23) + 14) + 14 := by omega
    omega
  · exact Or.inl ⟨h17, h⟩

end ErdosStraus.Character
