import UnifiedEndpoint
import CoverWitness
import CharacterObstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! # The simultaneous nonsquares modulo 11 and 17

We use six base residues modulo 280 and lift each by 187 digits. The kernel
checks that every eligible lift has a certificate. The lifting proof then
works for every prime in the indicated progressions.
-/

namespace ErdosStraus.ElevenSeventeen

open ErdosStraus.Upstream ErdosStraus.UnifiedEndpoint ErdosStraus.Character
open ErdosStraus.Cover

variable {p d e t w V : ℕ}

/-- Use the complementary divisor of the endpoint square in either type. -/
theorem orderedOfComplement (prime : p.Prime) (res : p % 4 = 1)
    (ht : 0 < t) (unit : t.Coprime d) (split : d * e = p)
    (hv : 0 < V) (shift : V + d = 4 * t) (sq : w ∣ t ^ 2)
    (row : V ∣ 4 * w + e) : OrderedTarget p := by
  have cop := ((shiftUnit shift unit).pow_right 2).of_dvd_right sq
  obtain ⟨A, hA⟩ := sq
  apply orderedUnitOfTest prime res ht unit split (by omega)
    (show A ∣ t ^ 2 from ⟨w, hA.trans (Nat.mul_comm w A)⟩)
  rw [show 4 * t - d = V by omega]
  apply cop.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right V (t * w))).mpr
  have eq : w * (d * t + e * A) + V * (t * w) = (4 * w + e) * t ^ 2 := by
    calc
      _ = (V + d) * t * w + e * (w * A) := by ring
      _ = _ := by rw [shift, ← hA]; ring
  rw [eq]
  exact dvd_mul_of_dvd_left row _

/-- Fixed divisors for the two endpoint tests, with a variable period. -/
inductive Row where
  | first (q w h : ℕ)
  | second (h w : ℕ)

def check (M r : ℕ) : Row → Bool
  | .first q n h => decide (0 < h ∧ h < 3 * r ∧ 4 * q ∣ M ∧
      4 * q ∣ r + h ∧ n ∣ q ^ 2 ∧ h ∣ 4 * n + 1)
  | .second h n => decide (0 < h ∧ h ∣ M ∧ h + 1 = 4 * ((h + 1) / 4) ∧
      n ∣ ((h + 1) / 4) ^ 2 ∧ h ∣ 4 * n + r)

theorem lift {M : ℕ} (prime : p.Prime) (res : p % 4 = 1)
    (C : Row) (valid : check M (p % M) C = true) : OrderedTarget p := by
  have decomp := Nat.mod_add_div p M
  have hp := prime.pos
  cases C with
  | first q n h =>
    simp only [check, decide_eq_true_eq] at valid
    obtain ⟨hh, small, period, base, sq, row⟩ := valid
    have full : 4 * q ∣ p + h := by
      rw [show p + h = p % M + h + M * (p / M) by omega]
      exact Nat.dvd_add base (dvd_mul_of_dvd_left period _)
    obtain ⟨j, hj⟩ := full
    have shift : h + p = 4 * (q * j) := by rw [← Nat.mul_assoc, ← hj, Nat.add_comm]
    have low : q * j < p := by omega
    have unit : (q * j).Coprime p := by
      apply Nat.Coprime.symm
      exact prime.coprime_iff_not_dvd.mpr (fun hdiv =>
        (Nat.not_le_of_lt low) (Nat.le_of_dvd (by omega : 0 < q * j) hdiv))
    apply orderedOfComplement prime res (by omega : 0 < q * j) unit
      (Nat.mul_one p) hh shift _ row
    rw [mul_pow]
    exact dvd_mul_of_dvd_left sq _
  | second h n =>
    simp only [check, decide_eq_true_eq] at valid
    obtain ⟨hh, period, shift, sq, row⟩ := valid
    have full : h ∣ 4 * n + p := by
      rw [show 4 * n + p = 4 * n + p % M + M * (p / M) by omega]
      exact Nat.dvd_add row (dvd_mul_of_dvd_left period _)
    exact orderedOfComplement prime res (by omega : 0 < (h + 1) / 4)
      (Nat.coprime_one_right _) (Nat.one_mul p) hh shift sq full

private def menu : List Row :=
  [ .second 11 1, .second 11 3, .second 11 9, .second 55 4, .second 55 49,
    .first 17 17 3, .first 17 17 23, .first 34 68 7, .first 34 68 39,
    .second 119 3, .second 119 5, .second 119 6, .second 119 10, .second 119 12,
    .second 119 20, .second 119 45, .second 119 75, .second 119 90,
    .second 119 150, .second 119 180, .second 119 300,
    .first 187 3179 27, .first 187 3179 471,
    .first 238 1666 31, .first 238 1666 215,
    .first 385 13475 159, .first 385 13475 339,
    .first 1190 83300 439, .first 1190 83300 759,
    .first 2618 201586 335, .first 2618 201586 2407 ]

private def neg11 (a : ℕ) : Bool := (a ^ 5 % 11 == 10)
private def neg17 (a : ℕ) : Bool := (a ^ 8 % 17 == 16)

private def covered (r : ℕ) : Bool :=
  !(neg11 (r % 11) && neg17 (r % 17)) || menu.any (check 52360 r)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ j : Fin 187,
    covered (1 + 280 * j.val) = true ∧ covered (121 + 280 * j.val) = true ∧
    covered (169 + 280 * j.val) = true ∧ covered (9 + 280 * j.val) = true ∧
    covered (81 + 280 * j.val) = true ∧ covered (249 + 280 * j.val) = true := by
  decide

private theorem liftRows (rows : SquareRow840 (p % 840)) :
    covered (p % 52360) = true := by
  let j : Fin 187 := ⟨(p / 280) % 187, Nat.mod_lt _ (by decide)⟩
  have digit : p % 52360 = p % 280 + 280 * j.val := by
    dsimp [j]
    have e := Nat.mod_add_div p 280
    have h := Nat.mod_add_div (p / 280) 187
    have b := Nat.mod_lt p (by decide : 0 < 280)
    have k := Nat.mod_lt (p / 280) (by decide : 0 < 187)
    have split : p = (p % 280 + 280 * (p / 280 % 187)) +
        52360 * (p / 280 / 187) := by omega
    conv => lhs; rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨a, b, c, d, e, f⟩ := table j
  rw [digit, ← Nat.mod_mod_of_dvd p (by decide : 280 ∣ 840)]
  rcases rows with h | h | h | h | h | h <;> rw [h]
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

private theorem ofSigns (prime : p.Prime) (rows : SquareRow840 (p % 840))
    (h11 : neg11 (p % 11) = true) (h17 : neg17 (p % 17) = true) :
    OrderedTarget p := by
  have res : p % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 840)]
    rcases rows with h | h | h | h | h | h <;> rw [h]
  have ok := liftRows rows
  unfold covered at ok
  rw [Nat.mod_mod_of_dvd p (by decide : 11 ∣ 52360),
      Nat.mod_mod_of_dvd p (by decide : 17 ∣ 52360), h11, h17] at ok
  have good : menu.any (check 52360 (p % 52360)) = true := by simpa using ok
  obtain ⟨C, _, valid⟩ := List.any_eq_true.mp good
  exact lift prime res C valid

/-- The square-root formulation does not require a lower bound on the input. -/
theorem orderedOfNonsquares (prime : p.Prime) (rows : SquareRow840 (p % 840))
    (h11 : ¬ SquareMod 11 p) (h17 : ¬ SquareMod 17 p) : OrderedTarget p := by
  have tab11 : ∀ a : Fin 11, (¬ ∃ t : Fin 11, t.val * t.val % 11 = a.val) →
      neg11 a.val = true := by decide
  have tab17 : ∀ a : Fin 17, (¬ ∃ t : Fin 17, t.val * t.val % 17 = a.val) →
      neg17 a.val = true := by decide
  exact ofSigns prime rows
    (tab11 ⟨p % 11, Nat.mod_lt p (by decide)⟩ (fun h =>
      h11 ((boundedRoot (by decide : 0 < 11)).mpr h)))
    (tab17 ⟨p % 17, Nat.mod_lt p (by decide)⟩ (fun h =>
      h17 ((boundedRoot (by decide : 0 < 17)).mpr h)))

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The same theorem with the standard Legendre symbols. -/
theorem orderedOfLegendre (prime : p.Prime) (rows : SquareRow840 (p % 840))
    (h11 : legendreSym 11 (p : ℤ) = -1) (h17 : legendreSym 17 (p : ℤ) = -1) :
    OrderedTarget p := by
  have tab11 : ∀ a : Fin 11, jacobiSym (a.val : ℤ) 11 = -1 → neg11 a.val = true := by
    intro a
    fin_cases a <;> norm_num <;> decide
  have tab17 : ∀ a : Fin 17, jacobiSym (a.val : ℤ) 17 = -1 → neg17 a.val = true := by
    intro a
    fin_cases a <;> norm_num <;> decide
  apply ofSigns prime rows
  · apply tab11 ⟨p % 11, Nat.mod_lt _ (by decide)⟩
    dsimp only
    rw [Int.natCast_mod, ← jacobiSym.mod_left, ← jacobiSym.legendreSym.to_jacobiSym]
    exact h11
  · apply tab17 ⟨p % 17, Nat.mod_lt _ (by decide)⟩
    dsimp only
    rw [Int.natCast_mod, ← jacobiSym.mod_left, ← jacobiSym.legendreSym.to_jacobiSym]
    exact h17

end ErdosStraus.ElevenSeventeen
