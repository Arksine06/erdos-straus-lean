import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-!
Jacobi symbols and sufficient divisor tests for rows 3, 7 and 15.
The conclusions here are divisor predicates.
-/

namespace ErdosStraus.RowSigns

theorem window {v i : ℤ} (hv : 1 ≤ v) :
    (-v ≤ i ∧ i ≤ 2*v+2) ↔ (-v ≤ i ∧ i ≤ v) ∨ (2 ≤ i ∧ i ≤ 2*v+2) := by
  omega

theorem neg3 {q : ℕ} (hn : jacobiSym q 3 = -1) : q % 3 = 2 := by
  rw [jacobiSym.mod_left, ← Int.natCast_emod] at hn
  have h : q % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases q % 3
  all_goals norm_num at hn
  all_goals norm_num

theorem neg7 {q : ℕ} (hn : jacobiSym q 7 = -1) : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6 := by
  rw [jacobiSym.mod_left, ← Int.natCast_emod] at hn
  have h : q % 7 < 7 := Nat.mod_lt _ (by decide)
  interval_cases q % 7
  all_goals norm_num at hn
  all_goals norm_num

theorem neg15 {q : ℕ} (hn : jacobiSym q 15 = -1) :
    q % 15 = 7 ∨ q % 15 = 11 ∨ q % 15 = 13 ∨ q % 15 = 14 := by
  rw [jacobiSym.mod_left, ← Int.natCast_emod] at hn
  have h : q % 15 < 15 := Nat.mod_lt _ (by decide)
  interval_cases q % 15
  all_goals norm_num at hn
  all_goals norm_num

def HitI (p x H : ℕ) : Prop := ∃ d : ℕ, d ∣ x^2 ∧ H ∣ p*x+d
def HitII (x H : ℕ) : Prop := ∃ d : ℕ, d ∣ x^2 ∧ d < x ∧ H ∣ x+d

theorem first {p x H e : ℕ} (hrow : p + H = 4*x) (he : e ∣ x^2) (hm : H ∣ 4*e+1) :
    HitI p x H := by
  obtain ⟨d,hd⟩ := he
  refine ⟨d, ⟨e, hd.trans (Nat.mul_comm e d)⟩, ?_⟩
  have h := dvd_mul_of_dvd_left hm d
  rw [show (4*e+1)*d = p*x+d + H*x from by
    calc
      _ = 4*(e*d)+d := by ring
      _ = (4*x)*x+d := by rw [← hd]; ring
      _ = _ := by rw [← hrow]; ring] at h
  exact (Nat.dvd_add_iff_left (dvd_mul_right H x)).mpr h

theorem second {x H a b : ℕ} (hx : 0 < x) (ha : a ∣ x) (hb : b ∣ x)
    (hlt : a < b) (hm : H ∣ a+b) : HitII x H := by
  obtain ⟨k,hk⟩ := hb
  have kp : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
  refine ⟨a*k, ?_, ?_, ?_⟩
  · rw [pow_two]
    exact Nat.mul_dvd_mul ha ⟨b, hk.trans (Nat.mul_comm b k)⟩
  · rw [hk]
    exact Nat.mul_lt_mul_of_pos_right hlt kp
  · rw [hk, Nat.add_comm, ← Nat.add_mul]
    exact dvd_mul_of_dvd_left hm k

theorem three {p x q : ℕ} (hrow : p + 3 = 4*x) (hq : q ∣ x)
    (hn : jacobiSym q 3 = -1) : HitI p x 3 ∧ HitII x 3 := by
  have r := neg3 hn
  exact ⟨first hrow (show q ∣ x^2 by rw [pow_two]; exact dvd_mul_of_dvd_left hq x) (by omega),
    second (by omega) (one_dvd x) hq (by omega) (by omega)⟩

theorem powers {x q : ℕ} (hx : 2 ∣ x) (hq : q ∣ x) (hp : q.Prime) (hne : 2 ≠ q) :
    (2*q ∣ x) ∧ (q ∣ x^2) ∧ (2*q ∣ x^2) ∧ (4*q ∣ x^2) := by
  have ht := Nat.Prime.dvd_mul_of_dvd_ne hne Nat.prime_two hp hx hq
  rw [pow_two]
  refine ⟨ht, dvd_mul_of_dvd_left hq x, dvd_mul_of_dvd_left ht x, ?_⟩
  rw [show 4*q = 2*(2*q) by ring]
  exact Nat.mul_dvd_mul hx ht

theorem seven {p x q : ℕ} (hrow : p + 7 = 4*x) (hp : p % 8 = 1)
    (hqp : q.Prime) (hq : q ∣ x) (hn : jacobiSym q 7 = -1) :
    HitI p x 7 ∧ HitII x 7 := by
  have r := neg7 hn
  have hx : 2 ∣ x := by omega
  obtain ⟨ht,ha,hb,hc⟩ := powers hx hq hqp (by omega)
  rcases r with r | r | r
  · exact ⟨first hrow hc (by omega), second (by omega) (one_dvd x) ht (by omega) (by omega)⟩
  · exact ⟨first hrow ha (by omega), second (by omega) hx hq (by omega) (by omega)⟩
  · exact ⟨first hrow hb (by omega), second (by omega) (one_dvd x) hq (by omega) (by omega)⟩

theorem fifteen {p x q : ℕ} (hrow : p + 15 = 4*x) (hp : p % 8 = 1)
    (hqp : q.Prime) (hq : q ∣ x) (hn : jacobiSym q 15 = -1) :
    HitI p x 15 ∨ HitII x 15 := by
  have r := neg15 hn
  have hx : 2 ∣ x := by omega
  obtain ⟨ht,ha,hb,hc⟩ := powers hx hq hqp (by omega)
  rcases r with r | r | r | r
  · exact Or.inr (second (by omega) (one_dvd x) ht (by omega) (by omega))
  · exact Or.inl (first hrow ha (by omega))
  · exact Or.inl (first hrow hb (by omega))
  · exact Or.inl (first hrow hc (by omega))

end ErdosStraus.RowSigns
