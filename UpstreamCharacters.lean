import Jacobi253
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! # Comparing the finite square tables with mathlib's standard symbols -/

namespace ErdosStraus.Character

private theorem local_mod (a q : ℕ) : legendreAt (a % q) q = legendreAt a q := by
  simp [legendreAt]

private theorem compareTable (q : ℕ) (hq : 0 < q)
    (ht : ∀ r : Fin q, legendreAt r.val q = jacobiSym (r.val : ℤ) q) (a : ℕ) :
    legendreAt a q = jacobiSym (a : ℤ) q := by
  calc
    _ = legendreAt (a % q) q := (local_mod a q).symm
    _ = jacobiSym ((a % q : ℕ) : ℤ) q := ht ⟨a % q, Nat.mod_lt a hq⟩
    _ = jacobiSym (a : ℤ) q := by rw [Int.natCast_mod, ← jacobiSym.mod_left]

private theorem table11 (r : Fin 11) : legendreAt r.val 11 = jacobiSym (r.val : ℤ) 11 := by
  fin_cases r <;> norm_num <;> decide

private theorem table23 (r : Fin 23) : legendreAt r.val 23 = jacobiSym (r.val : ℤ) 23 := by
  fin_cases r <;> norm_num <;> decide

/-- Agreement with mathlib for every numerator, including the nonunits. -/
theorem jacobi253_eq_mathlib (a : ℕ) : jacobi253 a = jacobiSym (a : ℤ) 253 := by
  rw [jacobi253_eq, compareTable 11 (by decide) table11, compareTable 23 (by decide) table23]
  exact (jacobiSym.mul_right (a : ℤ) 11 23).symm

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- The two local signs and the composite sign, stated using mathlib. -/
theorem doubleNegativeStandard (p : ℕ)
    (h : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921) :
    legendreSym 11 (p : ℤ) = -1 ∧ legendreSym 23 (p : ℤ) = -1 ∧
      jacobiSym (p : ℤ) 253 = 1 := by
  obtain ⟨h11, h23, h253⟩ := doubleNegativeJacobi253 p h
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym,
    ← compareTable 11 (by decide) table11, ← compareTable 23 (by decide) table23,
    ← jacobi253_eq_mathlib]
  exact ⟨h11, h23, h253⟩

end ErdosStraus.Character
