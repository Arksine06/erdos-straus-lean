/-
SPDX-License-Identifier: Apache-2.0

Extracted from the Lean development of Sushaan Kandukoori, Shrikrishna
Ramesh and Pranava Kumar. See LICENSE-Apache-2.0.txt.
https://github.com/sushaan-k/erdos-straus-lean/blob/f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660/ErdosStraus/Counting/Transfer.lean#L365-L398

Changes by Arksine: isolate this declaration, narrow its imports and use a
separate namespace. The statement and proof below are unchanged.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace ErdosStraus.KRKResidue

theorem positive_residue_lower (N q a : ℕ) (hq : 0 < q) :
    N / q ≤ ((Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q])).card := by
  let r := if a % q = 0 then q else a % q
  have hrpos : 0 < r := by
    dsimp [r]
    split_ifs with h
    · exact hq
    · omega
  have hrle : r ≤ q := by
    dsimp [r]
    split_ifs
    · exact le_rfl
    · exact (Nat.mod_lt a hq).le
  have hrmod : r ≡ a [MOD q] := by
    dsimp [r]
    split_ifs with h
    · change q % q = a % q
      simp [h]
    · exact Nat.mod_modEq _ _
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range (N / q))
    (t := (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q]))
    (fun k => r + k * q) (by
      intro k hk
      have hklt := Finset.mem_range.mp hk
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ?_⟩
      · calc
          r + k * q ≤ (k + 1) * q := by nlinarith
          _ ≤ (N / q) * q := Nat.mul_le_mul_right q (by omega)
          _ ≤ N := Nat.div_mul_le_self _ _
      · exact (show r + k * q ≡ r [MOD q] by
          simp [Nat.ModEq, Nat.add_mod]).trans hrmod)
    (by intro x hx y hy hxy; exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hxy))
  simpa using hcard

end ErdosStraus.KRKResidue
