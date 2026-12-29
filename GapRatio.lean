import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Reduce the ratio of two row indices. The Type I congruence rules out
a full denominator, and the two congruences fix the numerator modulo H.
-/

namespace ErdosStraus.GapRatio

/-- The reduction of 4xb/a has denominator at most x/2 and numerator
congruent to the denominator modulo H. The argument works without the
positivity assumption on a or the divisor restriction on b. -/
theorem reduce {p H x a b : ℕ} (hp : p.Prime) (h24 : p % 24 = 1)
    (he : H+p = 4*x) (hh : 0 < H) (hlt : H < p) (hb : 0 < b)
    (da : a ∣ x^2) (ca : H ∣ p*x+a) (cb : H ∣ x+b) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ 8*m ≤ p+H ∧ a*n = 4*x*b*m ∧
      ∃ j : ℤ, (n : ℤ) = m + j*H := by
  have hx : 0 < x := by omega
  have hc : Nat.Coprime H x := by
    have cp := (Nat.coprime_of_lt_prime hh.ne' hlt hp).symm
    have d := Nat.gcd_dvd_left H x
    have f : H.gcd x ∣ H+p := by
      rw [he]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right H x) _
    exact Nat.eq_one_of_dvd_coprimes cp d ((Nat.dvd_add_right d).mp f)
  obtain ⟨e,heq⟩ := da
  have ep : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,mul_zero] at heq
    exact (by positivity : 0 < x^2).ne' heq
  let g := x.gcd (4*e*b)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  -- If the fraction did not reduce, e would be coprime to x and divide x².
  have hg : 2 ≤ g := by
    by_contra! h
    have ce : Nat.Coprime x (4*e*b) := show g = 1 by omega
    have ex := ce.of_dvd_right (show e ∣ 4*e*b from
      dvd_mul_of_dvd_left (dvd_mul_left e 4) b)
    have eo : e = 1 := Nat.eq_one_of_dvd_coprimes (ex.pow_left 2)
      ⟨a,by rw [heq,mul_comm]⟩ (dvd_refl e)
    rw [eo,mul_one] at heq
    have hd : H ∣ 5*x^2 := by
      rw [show 5*x^2 = H*x + (p*x+a) from by
        rw [← heq]
        calc
          _ = (H+p)*x + x^2 := by rw [he]; ring
          _ = _ := by ring]
      exact dvd_add (dvd_mul_right H x) ca
    have d5 : H ∣ 5 := (hc.pow_right 2).dvd_of_dvd_mul_right hd
    have H5 := Nat.le_of_dvd (by decide : 0 < 5) d5
    rw [show H = 3 by omega] at d5
    exact (by decide : ¬ (3:ℕ) ∣ 5) d5
  obtain ⟨m,hm⟩ := (show g ∣ x from Nat.gcd_dvd_left _ _)
  obtain ⟨n,hn⟩ := (show g ∣ 4*e*b from Nat.gcd_dvd_right _ _)
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at hm; omega)
  have np : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,mul_zero] at hn
    exact (by positivity : 0 < 4*e*b).ne' hn
  have half : 2*m ≤ x := (Nat.mul_le_mul_right m hg).trans_eq hm.symm
  have ratio : a*n = 4*x*b*m := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      g*(a*n) = a*(g*n) := by ring
      _ = 4*(a*e)*b := by rw [← hn]; ring
      _ = 4*x*b*x := by rw [← heq]; ring
      _ = 4*x*b*(g*m) := by rw [← hm]
      _ = _ := by ring
  refine ⟨m,n,mp,np,by omega,ratio,?_⟩
  have ca' : H ∣ p*x+4*x*b := by
    rw [← he, show p*x+(H+p)*b = p*(x+b)+H*b by ring]
    exact dvd_add (dvd_mul_of_dvd_right cb p) (dvd_mul_right H b)
  have eq : a ≡ 4*x*b [MOD H] :=
    Nat.ModEq.add_left_cancel' (p*x) <|
      (Nat.modEq_zero_iff_dvd.mpr ca).trans (Nat.modEq_zero_iff_dvd.mpr ca').symm
  have cop : Nat.Coprime H a := (hc.pow_right 2).of_dvd_right ⟨e,heq⟩
  have off : m ≡ n [MOD H] := by
    apply Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
    rw [ratio]
    exact eq.mul_right m
  obtain ⟨j,hj⟩ := off.dvd
  exact ⟨j,by rw [mul_comm j]; omega⟩

end ErdosStraus.GapRatio
