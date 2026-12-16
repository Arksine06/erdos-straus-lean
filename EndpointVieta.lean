import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vieta descent for a repeated Type II endpoint

The signed descent is independent of coprimality. Its integer
divisibilities precede the specialization to primitive pairs.
-/

namespace ErdosStraus.EndpointVieta

/-- The other root lies strictly below the old smaller root. The signed
difference changes by C L, so its residue survives the whole descent. -/
theorem descent {C h L M : ℤ} (gap : h^2 < C) (lo : 0 ≤ L) (lt : L < M)
    (eq : (M-L+h)^2 = C*L*M) :
    C ∣ M-L+h ∧ (0 < h → C ∣ M) ∧ (h < 0 → C ∣ L) := by
  generalize e : M.toNat = n
  induction n using Nat.strong_induction_on generalizing M L h with
  | h n ih =>
    by_cases zero : L = 0
    · subst L
      have hz : M-0+h = 0 := sq_eq_zero_iff.mp (by simpa only [mul_zero,zero_mul] using eq)
      refine ⟨by rw [hz]; exact dvd_zero _,?_,fun _ => dvd_zero _⟩
      omega
    have pos : 0 < M := by omega
    have ll : 1 ≤ L := by omega
    let P := C*L+2*L-2*h-M
    have prod : M*P = (L-h)^2 := by unfold P; linear_combination -eq
    have nonneg : 0 ≤ P := by
      apply (mul_le_mul_iff_right₀ pos).mp
      rw [mul_zero,prod]
      exact sq_nonneg _
    have diff : (M-L)*(L-P) = C*L^2-h^2 := by unfold P; linear_combination eq
    have cp : 0 < C := lt_of_le_of_lt (sq_nonneg h) gap
    have high : P < L := by
      have big : 1 ≤ L^2 := by nlinarith
      have key : 0 < (M-L)*(L-P) := by
        rw [diff,sub_pos]
        exact gap.trans_le (by simpa using mul_le_mul_of_nonneg_left big cp.le)
      exact sub_pos.mp (pos_of_mul_pos_right key (sub_nonneg.mpr lt.le))
    have next : (L-P+ -h)^2 = C*P*L := by unfold P; linear_combination eq
    obtain ⟨dh,dplus,dminus⟩ := ih L.toNat (by omega) (by rw [neg_sq]; exact gap) nonneg high next rfl
    have cur : C ∣ M-L+h := by
      rw [show M-L+h = L-P+ -h+C*L by unfold P; ring]
      exact dvd_add dh (dvd_mul_right _ _)
    refine ⟨cur,?_,fun hn => dplus (by omega)⟩
    intro hp
    have pd := dminus (by omega)
    have all := dvd_add (dvd_add cur dh) pd
    rwa [show M-L+h+(L-P+ -h)+P = M by ring] at all

/-- Applied before passing to a primitive pair, both entries already
contain the step k. The endpoint is divisible by m k v. -/
theorem stepDivides {m z k v L M : ℤ} (hm : 2 ≤ m) (hk : 0 < k) (hv : 0 < v)
    (hl : 0 < L) (lt : L < M) (step : M-L = k*(m*z-1)) (square : z^2 = v*L*M) :
    m*k*v ∣ z ∧ m^2*k^2*v ∣ M ∧ k ∣ L ∧ k ∣ M := by
  have key : M-L+k = m*k*z := by rw [step]; ring
  have big : k^2 < m^2*k^2*v := by
    have h₁ : 1 < m^2*v := by
      have h₂ : 1 < m^2 := by nlinarith
      have aux := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (sq_nonneg m)
      exact h₂.trans_le (by simpa using aux)
    have h := mul_lt_mul_of_pos_right h₁ (show 0 < k^2 by positivity)
    linarith only [h]
  have eq : (M-L+k)^2 = m^2*k^2*v*L*M := by rw [key,mul_pow,square]; ring
  obtain ⟨dz,dM,_⟩ := descent big hl.le lt eq
  have dm := dM hk
  have div : k ∣ M := dvd_trans (show k ∣ m^2*k^2*v from ⟨m^2*k*v,by ring⟩) dm
  have dl : k ∣ L := (dvd_sub_right div).mp ⟨_,step⟩
  refine ⟨?_,dm,dl,div⟩
  rw [key,show m^2*k^2*v = m*k*(m*k*v) by ring] at dz
  exact (mul_dvd_mul_iff_left (show m*k ≠ 0 by positivity)).mp dz


/-- In lowest terms the gap is a single step. -/
theorem primitive {m z V k v L M : ℕ} (hm : 2 ≤ m) (hk : 0 < k) (hv : 0 < v)
    (hl : 0 < L) (lt : L < M) (form : V+1 = m*z) (step : M = L+k*V)
    (square : z^2 = v*L*M) (cop : L.Coprime M) :
    k = 1 ∧ m*v ∣ z ∧ m^2*v ∣ M := by
  have e : (M : ℤ)-L = k*((m : ℤ)*z-1) := by
    have e₁ : (M : ℤ) = L+k*(V : ℤ) := by exact_mod_cast step
    have e₂ : (V : ℤ)+1 = m*(z : ℤ) := by exact_mod_cast form
    linear_combination e₁ + (k : ℤ)*e₂
  have sq : (z : ℤ)^2 = (v : ℤ)*L*M := by exact_mod_cast square
  obtain ⟨div,dm,dl,dr⟩ := stepDivides (m := m) (by omega) (by omega) (by omega)
    (by omega) (by omega) e sq
  have one := Nat.eq_one_of_dvd_coprimes cop (Int.ofNat_dvd.mp dl) (Int.ofNat_dvd.mp dr)
  subst k
  simp only [Nat.cast_one,mul_one,one_pow] at div dm
  exact ⟨rfl,by exact_mod_cast div,by exact_mod_cast dm⟩

private theorem units {m p z D V t : ℕ} (form : V+1 = m*z)
    (dv : D ∣ z^2) (hit : V*t = z+p*D) : V.Coprime (p*D) := by
  have vz : V.Coprime z := by
    have d := Nat.gcd_dvd_left V z
    have e := dvd_mul_of_dvd_right (Nat.gcd_dvd_right V z) m
    rw [← form] at e
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right d).mpr e)
  have vp : V.Coprime p := by
    have d := Nat.gcd_dvd_left V p
    have a := dvd_mul_of_dvd_left d t
    rw [hit] at a
    have dz := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right V p) D)).mpr a
    exact Nat.eq_one_of_dvd_coprimes vz d dz
  exact vp.mul_right ((vz.pow_right 2).of_dvd_right dv)

/-- Given two genuine hits at the same endpoint, the endpoint is
a multiple of the numerator. The two larger multipliers differ by
p times the gcd of the two divisors. Primality is not used. -/
theorem doubleHit {m p z D E V t u : ℕ} (hm : 2 ≤ m) (hz : 0 < z)
    (form : V+1 = m*z) (dv : D ∣ z^2) (ev : E ∣ z^2) (lt : D < E)
    (ht : V*t = z+p*D) (hu : V*u = z+p*E) :
    m ∣ z ∧ E = D+D.gcd E*V ∧ u = t+p*D.gcd E := by
  have hv : 0 < V := by have := Nat.mul_le_mul hm hz; omega
  have hd := Nat.pos_of_dvd_of_pos dv (show 0 < z^2 by positivity)
  obtain ⟨L,M,cop,ed,ee⟩ := Nat.exists_coprime D E
  let g := D.gcd E
  change D = L*g at ed
  change E = M*g at ee
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hl := Nat.pos_of_mul_pos_right (show 0 < L*g by omega)
  have lm : L < M := Nat.lt_of_mul_lt_mul_right (show L*g < M*g by omega)
  have pg := (units form dv ht).of_dvd_right
    (show p*g ∣ p*D from Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left D E))
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le lm.le
  have gap : V*u = V*t + p*g*i := by rw [hu,ht,ee,ed,hi]; ring
  have di : V ∣ i := by
    apply pg.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right V t)).mpr
    rw [← gap]
    exact Nat.dvd_mul_right _ _
  obtain ⟨k,ek⟩ := di
  have step : M = L+k*V := by rw [hi,ek,mul_comm V k]
  have hk := Nat.pos_of_mul_pos_right (show 0 < k*V by omega)
  obtain ⟨r,er⟩ := dvd_trans (Nat.gcd_dvd_left D E) dv
  change z^2 = g*r at er
  have dl : L ∣ r := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← er,mul_comm g L,← ed]
    exact dv
  have dm : M ∣ r := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← er,mul_comm g M,← ee]
    exact ev
  obtain ⟨v,ev'⟩ := cop.mul_dvd_of_dvd_of_dvd dl dm
  have square : z^2 = (g*v)*L*M := by rw [er,ev']; ring
  have pos := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (show 0 < g*v*L*M by rw [← square]; positivity))
  obtain ⟨one,div,_⟩ := primitive hm hk pos hl lm form step square cop
  have ii : i = V := by rw [ek,one,mul_one]
  refine ⟨dvd_trans (Nat.dvd_mul_right m _) div,?_,?_⟩
  · change E = D+g*V
    rw [ee,ed,hi,ii]
    ring
  · apply Nat.eq_of_mul_eq_mul_left hv
    change V*u = V*(t+p*g)
    rw [gap,ii]
    ring

end ErdosStraus.EndpointVieta
