import ReverseSpacing
import PairSpacing

/-!
Exact spacing of two solutions with a prescribed first denominator.

The equivalence concerns existence. It does not assert that every prime
supplies such a pair, or that every pair of solutions has these differences.
-/

namespace ErdosStraus.ExactSpacing

theorem characterize {p x H : ℕ} (he : H+p = 4*x) (hp : p.Prime)
    (hh : 0 < H) (hlt : H < p) :
    (∃ w : ℕ, 0 < w ∧ 4*w ∣ x ∧ H ∣ 4*w+1) ↔
    ∃ y z t D : ℕ, 0 < t ∧ 0 < D ∧ PairSpacing.Sol p x (y+t) z ∧
      PairSpacing.Sol p x y (z+D) ∧ 4*t*D = p*x := by
  have hcp := (Nat.coprime_of_lt_prime hh.ne' hlt hp).symm
  have hcx : Nat.Coprime H x := by
    have g := Nat.gcd_dvd_left H x
    have d : H.gcd x ∣ H+p := by rw [he]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right H x) _
    have e := (Nat.dvd_add_right g).mp d
    exact Nat.eq_one_of_dvd_one (show H.gcd x ∣ 1 by
      exact hcp.gcd_eq_one ▸ Nat.dvd_gcd g e)
  have hc := hcp.mul_right hcx
  constructor
  · rintro ⟨w,hw,⟨t,ht⟩,hd⟩
    have tp : 0 < t := Nat.pos_of_ne_zero (by intro z; rw [z, mul_zero] at ht; omega)
    obtain ⟨y,z,a,b,c⟩ := PairSpacing.paired hw tp ht he hh hlt hd hc
    exact ⟨y,z,t,p*w,tp,Nat.mul_pos hp.pos hw,a,b,c⟩
  · rintro ⟨y,z,t,D,ht,hd,a,b,c⟩
    obtain ⟨w,hw,_,e,f⟩ := ReverseSpacing.back he hp hh hc ht hd a b c
    exact ⟨w,hw,⟨t,e⟩,f⟩

end ErdosStraus.ExactSpacing
