import CoverElevenSeventeen

/-! # Simultaneous nonsquares modulo 13 and 17

The four finite checks lift the current residue list by 17, 13, 11 and 2.
They use fixed endpoint tests and two more certificates at the first
denominator. Each lifting lemma works on a whole progression.
-/

namespace ErdosStraus.ThirteenSeventeen

open ErdosStraus.ElevenSeventeen ErdosStraus.Upstream ErdosStraus.Universal
open ErdosStraus.Character ErdosStraus.Cover

variable {p t h n M q : ℕ}

/-- A divisor n of t squared with h dividing t + n supplies both multiples of p. -/
theorem pairedMultiples (prime : p.Prime) (res : p % 4 = 1)
    (ht : 0 < t) (unit : t.Coprime p) (hh : 0 < h) (shift : h + p = 4 * t)
    (sq : n ∣ t ^ 2) (row : h ∣ t + n) : OrderedTarget p := by
  have cop := ((ErdosStraus.UnifiedEndpoint.shiftUnit shift unit).pow_right 2).of_dvd_right sq
  obtain ⟨B, hB⟩ := sq
  have other : h ∣ t + B := by
    apply cop.dvd_of_dvd_mul_left
    rw [show n * (t + B) = t * (t + n) by
      rw [Nat.mul_add n t B, ← hB]; ring]
    exact dvd_mul_of_dvd_right row t
  obtain ⟨y, hy⟩ := row
  obtain ⟨z, hz⟩ := other
  have hypos : 0 < y := Nat.pos_of_mul_pos_left (hy ▸ Nat.add_pos_left ht n)
  have hzpos : 0 < z := Nat.pos_of_mul_pos_left (hz ▸ Nat.add_pos_left ht B)
  have balance : h * y * z = t * (y + z) := by
    apply Nat.eq_of_mul_eq_mul_left hh
    calc
      _ = (h * y) * (h * z) := by ring
      _ = t * (h * y + h * z) := by
        rw [← hy, ← hz]
        calc
          _ = n * B + t * (t + n + B) := by ring
          _ = _ := by rw [← hB]; ring
      _ = _ := by ring
  have sol : Decomposition p t (p * y) (p * z) := by
    refine ⟨ht, Nat.mul_pos prime.pos hypos, Nat.mul_pos prime.pos hzpos, ?_⟩
    calc
      _ = p ^ 2 * (h * y * z + p * y * z) := by rw [← shift]; ring
      _ = _ := by rw [balance]; ring
  exact (strictIffOrderedTarget prime.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res prime.eq_one_or_self_of_dvd sol)

private structure Extra where
  first : Bool
  h : ℕ
  q : ℕ
  n : ℕ

private def extraCheck (period r : ℕ) (C : Extra) : Bool :=
  let h := C.h
  let q := C.q
  let n := C.n
  decide (0 < q ∧ 0 < h ∧ h < 3 * r ∧ 4 * q ∣ period ∧ 4 * q ∣ r + h ∧
    n ∣ q ^ 2 ∧ (if C.first then q * h ∣ period ∧ q * h ∣ n * (r + h) + q
    else 4 * h ∣ period ∧ 4 * h ∣ r + h + 4 * n))

private theorem extraLift (prime : p.Prime) (res : p % 4 = 1)
    (C : Extra) (valid : extraCheck M (p % M) C = true) : OrderedTarget p := by
  obtain ⟨first, h, q, n⟩ := C
  simp only [extraCheck, decide_eq_true_eq] at valid
  obtain ⟨hq, hh, small, period, base, sq, row⟩ := valid
  have decomp : p + h = p % M + h + M * (p / M) := by
    have := Nat.mod_add_div p M
    omega
  have full : 4 * q ∣ p + h := by
    rw [decomp]
    exact Nat.dvd_add base (dvd_mul_of_dvd_left period _)
  obtain ⟨j, hj⟩ := full
  have shift : h + p = 4 * (q * j) := by rw [← Nat.mul_assoc, ← hj, Nat.add_comm]
  have ht : 0 < q * j := by omega
  have unit : (q * j).Coprime p := by
    apply Nat.Coprime.symm
    exact prime.coprime_iff_not_dvd.mpr (fun hdiv =>
      (Nat.not_le_of_lt (by omega : q * j < p)) (Nat.le_of_dvd ht hdiv))
  cases first with
  | true =>
    simp only [if_true] at row
    have hdiv : q * h ∣ n * (p + h) + q := by
      rw [decomp, Nat.mul_add, Nat.add_right_comm]
      exact Nat.dvd_add row.2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left row.1 _) _)
    have test : h ∣ 4 * (n * j) + 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left hq
      rw [show q * (4 * (n * j) + 1) = n * (p + h) + q by rw [hj]; ring]
      exact hdiv
    apply orderedOfComplement prime res ht unit (Nat.mul_one p) hh shift _ test
    rw [mul_pow]
    exact Nat.mul_dvd_mul sq (by rw [pow_two]; exact Nat.dvd_mul_right _ _)
  | false =>
    simp only [Bool.false_eq_true, if_false] at row
    have hdiv : 4 * h ∣ p + h + 4 * n := by
      rw [decomp, Nat.add_right_comm]
      exact Nat.dvd_add row.2 (dvd_mul_of_dvd_left row.1 _)
    apply pairedMultiples prime res ht unit hh shift
      (show n ∣ (q * j) ^ 2 by rw [mul_pow]; exact dvd_mul_of_dvd_left sq _)
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
    rw [show 4 * (q * j + n) = p + h + 4 * n by rw [hj]; ring]
    exact hdiv

private def Stage (M q : ℕ) (start rest : List ℕ) (sign : ℕ → Bool)
    (fixed : List Row) (extra : List Extra) : Prop :=
  ∀ r ∈ start, ∀ j : Fin q, let s := r + M * j.val
    sign (s % q) = true → s ∈ rest ∨ fixed.any (check (M * q) s) = true ∨
       extra.any (extraCheck (M * q) s) = true

private theorem advance {start rest : List ℕ} {sign : ℕ → Bool}
    {fixed : List Row} {extra : List Extra}
    (prime : p.Prime) (res : p % 4 = 1) (hq : 0 < q)
    (table : Stage M q start rest sign fixed extra)
    (prev : p % M ∈ start) (ok : sign (p % q) = true) :
    OrderedTarget p ∨ p % (M * q) ∈ rest := by
  have row := table _ prev ⟨p / M % q, Nat.mod_lt _ hq⟩
  dsimp only at row
  rw [← Nat.mod_mul, Nat.mod_mul_left_mod] at row
  rcases row ok with next | a | b
  · exact Or.inr next
  · obtain ⟨C, _, valid⟩ := List.any_eq_true.mp a
    exact Or.inl (lift prime res C valid)
  · obtain ⟨C, _, valid⟩ := List.any_eq_true.mp b
    exact Or.inl (extraLift prime res C valid)

private def start : List ℕ := [1,121,169,289,361,529]
private def r17 : List ℕ := [2521,5209,10921,11089]
private def r13 : List ℕ := [25201,102481,145321,168001]
private def r11 : List ℕ := [330961,1073521]
private def neg17 (a : ℕ) : Bool := a ^ 8 % 17 == 16
private def neg13 (a : ℕ) : Bool := a ^ 6 % 13 == 12

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem table17 : Stage 840 17 start r17 neg17
    [.second 119 75, .second 119 45, .first 17 17 23, .first 17 17 3,
     .first 238 1666 215, .second 119 12, .first 85 85 11, .first 34 68 39,
     .first 34 68 7, .second 119 10, .first 1190 83300 439, .second 119 20,
     .first 85 85 31, .second 119 6, .second 119 5, .second 119 3,
     .second 119 300, .second 119 180, .second 119 150, .second 119 90,
     .first 1190 83300 759, .first 238 1666 31] [] := by
  unfold Stage
  decide

private theorem table13 : Stage 14280 13 r17 r13 neg13
    [.second 39 2, .second 455 19, .second 39 5, .second 39 20,
     .second 39 50, .second 455 684] [] := by
  unfold Stage
  decide

private theorem table11 : Stage 185640 11 r13 r11 (fun a => a != 0)
    [.second 143 6, .second 935 351, .first 2618 201586 2407, .second 11 9,
     .first 187 3179 471, .first 187 3179 27, .second 143 8,
     .first 2618 201586 335, .second 11 3, .second 143 216, .second 935 156,
     .second 11 1, .first 715 39325 8279, .first 715 39325 19, .second 143 162]
    [⟨true,11,39,1⟩, ⟨true,11,39,9⟩, ⟨false,255,22,11⟩] := by
  unfold Stage
  decide

private theorem table2 : Stage 2042040 2 r11 [] (fun _ => true)
    [.first 572 12584 799] [⟨true,255,44,1936⟩, ⟨false,39,20,8⟩] := by
  unfold Stage
  decide

private theorem ofSigns (prime : p.Prime) (rows : SquareRow840 (p % 840))
    (h13 : neg13 (p % 13) = true) (h17 : neg17 (p % 17) = true) :
    OrderedTarget p := by
  have res : p % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 840)]
    rcases rows with h | h | h | h | h | h <;> rw [h]
  have nonzero : (p % 11 != 0) = true := by
    have div : ¬ 11 ∣ p := by
      intro hd
      rcases prime.eq_one_or_self_of_dvd 11 hd with h | h <;> omega
    simpa using mt Nat.dvd_of_mod_eq_zero div
  have base : p % 840 ∈ start := by simpa [start, SquareRow840] using rows
  rcases advance prime res (by decide) table17 base h17 with sol | a
  · exact sol
  rcases advance prime res (by decide) table13 a h13 with sol | b
  · exact sol
  rcases advance prime res (by decide) table11 b nonzero with sol | c
  · exact sol
  rcases advance prime res (by decide) table2 c rfl with sol | last
  · exact sol
  · simp at last

/-- A pair of nonsquares, defined by the absence of modular square roots. -/
theorem orderedOfNonsquares (prime : p.Prime) (rows : SquareRow840 (p % 840))
    (h13 : ¬ SquareMod 13 p) (h17 : ¬ SquareMod 17 p) : OrderedTarget p := by
  have tab13 : ∀ a : Fin 13, (¬ ∃ t : Fin 13, t.val * t.val % 13 = a.val) →
      neg13 a.val = true := by decide
  have tab17 : ∀ a : Fin 17, (¬ ∃ t : Fin 17, t.val * t.val % 17 = a.val) →
      neg17 a.val = true := by decide
  exact ofSigns prime rows
    (tab13 ⟨p % 13, Nat.mod_lt p (by decide)⟩ (fun h =>
      h13 ((boundedRoot (by decide : 0 < 13)).mpr h)))
    (tab17 ⟨p % 17, Nat.mod_lt p (by decide)⟩ (fun h =>
      h17 ((boundedRoot (by decide : 0 < 17)).mpr h)))

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The full branch with both Legendre symbols negative. -/
theorem orderedOfLegendre (prime : p.Prime) (rows : SquareRow840 (p % 840))
    (h13 : legendreSym 13 (p : ℤ) = -1) (h17 : legendreSym 17 (p : ℤ) = -1) :
    OrderedTarget p := by
  have tab13 : ∀ a : Fin 13, jacobiSym (a.val : ℤ) 13 = -1 → neg13 a.val = true := by
    intro a
    fin_cases a <;> norm_num <;> decide
  have tab17 : ∀ a : Fin 17, jacobiSym (a.val : ℤ) 17 = -1 → neg17 a.val = true := by
    intro a
    fin_cases a <;> norm_num <;> decide
  apply ofSigns prime rows
  · apply tab13 ⟨p % 13, Nat.mod_lt _ (by decide)⟩
    dsimp only
    rw [Int.natCast_mod, ← jacobiSym.mod_left, ← jacobiSym.legendreSym.to_jacobiSym]
    exact h13
  · apply tab17 ⟨p % 17, Nat.mod_lt _ (by decide)⟩
    dsimp only
    rw [Int.natCast_mod, ← jacobiSym.mod_left, ← jacobiSym.legendreSym.to_jacobiSym]
    exact h17

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Either certified branch suffices at a nonsquare modulo 17. -/
theorem orderedOfEither (prime : p.Prime) (rows : SquareRow840 (p % 840))
    (h17 : legendreSym 17 (p : ℤ) = -1)
    (other : legendreSym 11 (p : ℤ) = -1 ∨ legendreSym 13 (p : ℤ) = -1) :
    OrderedTarget p := by
  rcases other with h11 | h13
  · exact ErdosStraus.ElevenSeventeen.orderedOfLegendre prime rows h11 h17
  · exact ErdosStraus.ThirteenSeventeen.orderedOfLegendre prime rows h13 h17

end ErdosStraus.ThirteenSeventeen
