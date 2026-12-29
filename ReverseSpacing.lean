import UpstreamTarget
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Reconstruct the divisor parameter from the differences of a given pair.
-/

namespace ErdosStraus.ReverseSpacing

def Ordered (p x y z : ℕ) : Prop :=
  1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem split {p x H y z : ℕ} (he : H+p = 4*x) (hp : 0 < p)
    (hh : 0 < H) (h : Ordered p x y z) :
    ∃ u v : ℕ, H*y = p*x+u ∧ H*z = p*x+v ∧ u*v = (p*x)^2 ∧ u < p*x := by
  obtain ⟨hx,hxy,hyz,eq⟩ := h
  have xp : 0 < x := hx
  have yp := xp.trans hxy
  have zp := yp.trans hyz
  have cross := (ErdosStraus.Upstream.crossMultiplyIff hp xp yp zp).mpr eq
  have key : H*y*z = p*x*(y+z) := by
    suffices h : H*y*z+p*y*z=p*x*(y+z)+p*y*z from Nat.add_right_cancel h
    calc
      _ = (H+p)*y*z := by ring
      _ = _ := by rw [he, cross]; ring
  have l : p*x ≤ H*y := by
    apply Nat.le_of_mul_le_mul_right _ zp
    rw [key]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (l.trans (Nat.mul_le_mul_left H hyz.le))
  have uv : u*v = (p*x)^2 := by
    suffices h : (p*x)^2+p*x*(u+v)+u*v = (p*x)^2+p*x*(u+v)+(p*x)^2 from Nat.add_left_cancel h
    calc
      _ = (p*x+u)*(p*x+v) := by ring
      _ = H*(H*y*z) := by rw [←hu,←hv]; ring
      _ = p*x*(H*y+H*z) := by rw [key]; ring
      _ = _ := by rw [hu,hv]; ring
  have lt : u < v := by
    have a := Nat.mul_lt_mul_of_pos_left hyz hh
    omega
  refine ⟨u,v,hu,hv,uv,?_⟩
  by_contra! h
  have t := Nat.mul_lt_mul_of_le_of_lt h (lt_of_le_of_lt h lt) (lt_of_lt_of_le (by positivity : 0 < p*x) h)
  rw [←pow_two,uv] at t
  exact (lt_irrefl _ t)

theorem back {p x H y z t D : ℕ} (he : H+p = 4*x) (hp : p.Prime)
    (hh : 0 < H) (hc : Nat.Coprime H (p*x)) (ht : 0 < t) (hd : 0 < D)
    (A : Ordered p x (y+t) z) (B : Ordered p x y (z+D)) (gap : 4*t*D = p*x) :
    ∃ w : ℕ, 0 < w ∧ D = p*w ∧ x = 4*w*t ∧ H ∣ 4*w+1 := by
  obtain ⟨r,b,hr,hb,rb,small⟩ := split he hp.pos hh A
  obtain ⟨a,s,ha,hs,asq,_⟩ := split he hp.pos hh B
  rw [Nat.mul_add] at hr hs
  have er : r = a+H*t := by omega
  have es : s = b+H*D := by omega
  have ad : a*D = b*t := by
    apply Nat.eq_of_mul_eq_mul_left hh
    have lem : a*b+H*(a*D) = a*b+H*(b*t) := by
      calc
        _ = a*s := by rw [es]; ring
        _ = r*b := asq.trans rb.symm
        _ = _ := by rw [er]; ring
    exact Nat.add_left_cancel lem
  have eq : a*(a+H*t) = p*t*(p*t+H*t) := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      _ = r*(a*D) := by rw [er]; ring
      _ = (r*b)*t := by rw [ad]; ring
      _ = p*x*(p*x)*t := by rw [rb,pow_two]
      _ = p*x*(4*t*D)*t := by rw [gap]
      _ = p*t*((H+p)*t)*D := by rw [he]; ring
      _ = _ := by ring
  have ppos := hp.pos
  have mono : ∀ i j : ℕ, i < j → i*(i+H*t) < j*(j+H*t) := by
    intro i j h
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h.le)
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega : 0 < j))
  have ea : a = p*t := by
    rcases lt_trichotomy a (p*t) with h|h|h
    · exact ((mono _ _ h).ne eq).elim
    · exact h
    · exact ((mono _ _ h).ne eq.symm).elim
  have hlt : 4*t < p := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    calc
      _ = (H+p)*t := by rw [he]; ring
      _ = r := by rw [er,ea]; ring
      _ < _ := small
  have dp : p ∣ D := by
    have dv : p ∣ 4*t*D := by rw [gap]; exact dvd_mul_right p x
    exact (hp.dvd_mul.mp dv).resolve_left (Nat.not_dvd_of_pos_of_lt (by positivity) hlt)
  obtain ⟨w,hw⟩ := dp
  have xw : x=4*w*t := by
    apply Nat.eq_of_mul_eq_mul_left ppos
    calc
      _ = 4*t*D := gap.symm
      _ = _ := by rw [hw]; ring
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hw;omega)
  refine ⟨w,wp,hw,xw,?_⟩
  have cpt : Nat.Coprime H (p*t) := hc.of_dvd_right (by
    rw [xw]
    exact Nat.mul_dvd_mul_left p (dvd_mul_left t (4*w)))
  apply cpt.dvd_of_dvd_mul_left
  refine ⟨y,?_⟩
  rw [ha,ea,xw]
  ring

end ErdosStraus.ReverseSpacing
