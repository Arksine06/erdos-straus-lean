import DivisorRecovery
import PairedDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Construct a pair of strict solutions whose two positive differences have product px/4.
-/

namespace ErdosStraus.PairSpacing

open ErdosStraus.DivisorRecovery ErdosStraus.PairedDivisors

def Sol (p x y z : ℕ) : Prop :=
  1 ≤ x ∧ x < y ∧ y < z ∧
    (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem paired {p x H w t : ℕ} (hw : 0 < w) (ht : 0 < t)
    (hx : x = 4*w*t) (he : H+p = 4*x) (hH : 0 < H) (hlt : H < p)
    (hd : H ∣ 4*w+1) (hc : Nat.Coprime H (p*x)) :
    ∃ y z : ℕ, Sol p x (y+t) z ∧ Sol p x y (z+p*w) ∧ 4*t*(p*w) = p*x := by
  obtain ⟨a,b,c,d⟩ := hit1 hw ht hx he hH hlt hd
  obtain ⟨e,f,g,h⟩ := hit2 hw ht hx he hH hlt hd
  obtain ⟨Y,z,hY,hz,hsol1⟩ := recover he hH hlt hc a b c d
  obtain ⟨y,Z,hy,hZ,hsol2⟩ := recover he hH hlt hc e f g h
  rw [quotient1 hw ht hx he hH hlt hd] at hz
  rw [quotient2 hw ht hx he hH hlt hd] at hZ
  have h1 : Y = y+t := by
    apply Nat.eq_of_mul_eq_mul_left hH
    rw [Nat.mul_add, hY, hy]
    calc
      _ = p*x + (H+p)*t := by rw [he]
      _ = _ := by ring
  have h2 : Z = z+p*w := by
    apply Nat.eq_of_mul_eq_mul_left hH
    rw [Nat.mul_add, hZ, hz]
    calc
      _ = p*x + p*(H+p)*w := by rw [he]; ring
      _ = _ := by ring
  subst Y
  subst Z
  exact ⟨y,z,hsol1,hsol2,by rw [hx]; ring⟩

end ErdosStraus.PairSpacing
