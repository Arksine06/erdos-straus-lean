import ReverseSpacing
import PairSpacing

/-!
Recover divisor indices from the original strict equation. Below p/2,
the largest denominator is always divisible by p.
-/
namespace ErdosStraus.MixedIndices

open PairSpacing

/-- Exactly one multiple of p on a row with p not dividing x. -/
def First (p x y z : ℕ) : Prop :=
  (¬ p ∣ x) ∧ (((¬ p ∣ y) ∧ p ∣ z) ∨ (p ∣ y ∧ ¬ p ∣ z))

/-- Exactly two multiples of p on such a row. -/
def Second (p x y z : ℕ) : Prop :=
  (¬ p ∣ x) ∧ p ∣ y ∧ p ∣ z

variable {p H x y z : ℕ}

theorem last_multiple (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H)
    (hlt : H < p) (A : Sol p x y z) : p ∣ z := by
  obtain ⟨u,v,_,hv,huv,hu⟩ := ReverseSpacing.split he hp.pos hh A
  have xpos : 0 < x := A.1
  have upos : 0 < u := Nat.pos_of_dvd_of_pos
    (show u ∣ (p*x)^2 from ⟨v,huv.symm⟩) (pow_pos (Nat.mul_pos hp.pos xpos) 2)
  have vp : p ∣ v := by
    by_contra h
    have hcop := (hp.coprime_iff_not_dvd.mpr h).pow_left 2
    have div : p^2 ∣ u*v := by rw [huv, mul_pow]; exact dvd_mul_right _ _
    have low := Nat.le_of_dvd upos (hcop.dvd_of_dvd_mul_right div)
    have hi := Nat.mul_lt_mul_of_pos_left (show x < p by omega) hp.pos
    rw [pow_two] at low
    omega
  have hz : p ∣ H*z := by rw [hv]; exact Nat.dvd_add (dvd_mul_right _ _) vp
  exact (hp.dvd_mul.mp hz).resolve_left (Nat.not_dvd_of_pos_of_lt hh hlt)

theorem first (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H)
    (hlt : H < p) (A : Sol p x y z) (h : First p x y z) :
    ∃ a v : ℕ, 0 < a ∧ a ∣ x^2 ∧ H ∣ p*x+a ∧ H*y = p*x+a ∧
      H*z = p*x+v ∧ a*v = (p*x)^2 := by
  have hz := last_multiple hp he hh hlt A
  have hy := (h.2.resolve_right (fun hn => hn.2 hz)).1
  obtain ⟨a,v,ha,hv,eq,_⟩ := ReverseSpacing.split he hp.pos hh A
  have na : ¬p ∣ a := by
    intro d
    have dy : p ∣ H*y := by rw [ha]; exact Nat.dvd_add (dvd_mul_right _ _) d
    exact hy ((hp.dvd_mul.mp dy).resolve_left (Nat.not_dvd_of_pos_of_lt hh hlt))
  have dv : a ∣ (p*x)^2 := ⟨v,eq.symm⟩
  rw [mul_pow] at dv
  have da := ((hp.coprime_iff_not_dvd.mpr na).symm.pow_right 2).dvd_of_dvd_mul_left dv
  have xa : 0 < x := A.1
  exact ⟨a,v,Nat.pos_of_dvd_of_pos da (pow_pos xa 2),da,⟨y,ha.symm⟩,ha,hv,eq⟩

theorem second (hp : p.Prime) (he : H+p = 4*x) (hh : 0 < H)
    (hlt : H < p) (A : Sol p x y z) (h : Second p x y z) :
    ∃ b v : ℕ, 0 < b ∧ b ∣ x^2 ∧ H ∣ x+b ∧ H*y = p*x+p*b ∧
      H*z = p*x+v ∧ b*v = p*x^2 := by
  obtain ⟨u,v,hu,hv,eq,_⟩ := ReverseSpacing.split he hp.pos hh A
  have du : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p x)).mp
    (hu ▸ (show p ∣ H*y from dvd_mul_of_dvd_right h.2.1 H))
  have dv : p ∣ v := (Nat.dvd_add_right (dvd_mul_right p x)).mp
    (hv ▸ (show p ∣ H*z from dvd_mul_of_dvd_right h.2.2 H))
  obtain ⟨b,rfl⟩ := du
  obtain ⟨w,rfl⟩ := dv
  have bw : b*w = x^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [← mul_pow]
    exact (show p^2*(b*w) = p*b*(p*w) by ring).trans eq
  have db : b ∣ x^2 := ⟨w,bw.symm⟩
  have hx : 0 < x := A.1
  have dh : H ∣ p*(x+b) := ⟨y,by rw [hu, Nat.mul_add]⟩
  have cb := (Nat.coprime_of_lt_prime hh.ne' hlt hp).symm.dvd_of_dvd_mul_left dh
  refine ⟨b,p*w,Nat.pos_of_dvd_of_pos db (pow_pos hx 2),db,cb,hu,hv,?_⟩
  rw [← bw]
  ring

theorem minimum (hp : p.Prime) (h24 : p % 24 = 1) : 73 ≤ p := by
  by_contra! h
  have cases : p = 1 ∨ p = 25 ∨ p = 49 := by omega
  rcases cases with rfl | rfl | rfl <;> revert hp <;> decide

end ErdosStraus.MixedIndices
