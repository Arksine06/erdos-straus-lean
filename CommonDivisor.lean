import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat

namespace ErdosStraus.CommonDivisor

/-- Keep the input fixed. Multiplying the numerator by m corresponds to
restricting to triples all of whose coordinates are divisible by m. -/
def Sol (k p x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ (k / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem scale {k p m x y z : ℕ} (hm : 0 < m) :
    Sol (k*m) p x y z ↔ Sol k p (m*x) (m*y) (m*z) := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have eq : (k * m / p : ℚ) = 1 / x + 1 / y + 1 / z ↔
      (k / p : ℚ) = 1 / (m*x) + 1 / (m*y) + 1 / (m*z) := by
    rw [← mul_right_inj' hm']
    simp only [one_div, mul_inv_rev]
    field_simp
  unfold Sol
  simpa only [Nat.cast_mul, Nat.mul_pos_iff_of_pos_left hm,
    mul_lt_mul_iff_right₀ hm, and_congr_right_iff] using
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl eq)) :
      (0 < x ∧ x < y ∧ y < z ∧ _) ↔ (0 < x ∧ x < y ∧ y < z ∧ _))

theorem restrict {k p m : ℕ} (hm : 0 < m) :
    (∃ x y z, Sol (k*m) p x y z) ↔
    (∃ x y z, Sol k p x y z ∧ m ∣ x ∧ m ∣ y ∧ m ∣ z) := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨_,_,_,(scale hm).mp h,dvd_mul_right m x,dvd_mul_right m y,dvd_mul_right m z⟩
  · rintro ⟨_,_,_,h,⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩
    exact ⟨x,y,z,(scale hm).mpr h⟩

/-- The two reciprocal terms left after fixing any one denominator. -/
def Pair (h N y z : ℕ) : Prop := h*y*z = N*(y+z)

theorem product {h N y z d e : ℕ} (hh : 0 < h)
    (hd : h*y = N+d) (he : h*z = N+e) :
    Pair h N y z ↔ d*e = N^2 := by
  have aux : h*(h*y*z) + N^2 = h*(N*(y+z)) + d*e := by
    calc
      _ = (h*y)*(h*z) + N^2 := by ring
      _ = N*(h*y + h*z) + d*e := by rw [hd,he]; ring
      _ = _ := by ring
  unfold Pair
  constructor
  · intro a
    rw [a] at aux
    omega
  · intro a
    rw [a] at aux
    exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_right_cancel aux)

theorem spread {h N y z a b : ℕ} (hh : 0 < h) (hn : 0 < N)
    (hy : 0 < y) (hyz : y < z) (hp : Pair h N y z)
    (hab : b < a) (hmod : b ≡ a [MOD h])
    (ha : a ∣ h*y-N) (hb' : b ∣ h*z-N) :
    ∃ u v, 0 < u ∧ u < y ∧ z < v ∧ Pair h N u v ∧ y+z < u+v := by
  have hny : N < h*y := by
    apply Nat.lt_of_mul_lt_mul_right (a := z)
    unfold Pair at hp
    nlinarith
  have hnyz := Nat.mul_lt_mul_of_pos_left hyz hh
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb'
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hab.le).mp hmod
  have ha' : a = b+h*t := by omega
  have ht' : 0 < t := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at ht; omega
  have hr' : 0 < r := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hr; omega
  have hrs : r < s := by
    by_contra! h0
    have := Nat.mul_le_mul hab.le h0
    omega
  have ht1 := Nat.mul_lt_mul_of_pos_left hrs ht'
  have ht0 := Nat.mul_pos ht' hr'
  have h1 : h*y = N+a*r := by omega
  have h2 : h*z = N+b*s := by omega
  have he1 : h*y = N+b*r+h*(t*r) := by rw [h1,ha']; ring
  have hty : t*r < y := Nat.lt_of_mul_lt_mul_left (a := h) (by omega)
  have u : h*(y-t*r) = N+b*r := by rw [Nat.mul_sub]; omega
  have v : h*(z+t*s) = N+a*s := by rw [mul_add,h2,ha']; ring
  refine ⟨y-t*r,z+t*s,by omega,by omega,by omega,?_,by omega⟩
  apply (product hh u v).mpr
  rw [← (product hh h1 h2).mp hp]
  ring

theorem injective {h N y z g : ℕ} (hh : 0 < h) (hn : 0 < N)
    (hy : 0 < y) (hyz : y < z) (hp : Pair h N y z)
    (gy : g ∣ y) (gz : g ∣ z) (gn : g ∣ N)
    (best : ∀ u v, 0 < u → u < v → Pair h N u v → u+v ≤ y+z) :
    ∀ a b : ℕ, a ∣ g → b ∣ g → a % h = b % h → a = b := by
  have no (a b : ℕ) (ha : a ∣ g) (hb : b ∣ g) (hlt : b < a) (he : b % h = a % h) : False := by
    have ha' : a ∣ h*y-N :=
      ha.trans (Nat.dvd_sub (dvd_mul_of_dvd_right gy h) gn)
    have hb' : b ∣ h*z-N :=
      hb.trans (Nat.dvd_sub (dvd_mul_of_dvd_right gz h) gn)
    obtain ⟨u,v,hu,huy,hzv,hhp,gt⟩ :=
      spread hh hn hy hyz hp hlt he ha' hb'
    exact (Nat.not_lt_of_ge (best u v hu (by omega) hhp)) gt
  intro a b ha hb he
  rcases lt_trichotomy a b with hlt|eq|hlt
  · exact (no b a hb ha hlt he).elim
  · exact eq
  · exact (no a b ha hb hlt he.symm).elim

/-- In lowest terms the divisor test detects every way of lowering
the smaller of the other two denominators. -/
theorem exchange_iff {h N y z : ℕ} (hh : 0 < h) (hn : 0 < N)
    (hc : Nat.Coprime h N) (hy : 0 < y) (hyz : y < z) (hp : Pair h N y z) :
    (∃ u v, 0 < u ∧ u < y ∧ z < v ∧ Pair h N u v ∧ y+z < u+v) ↔
    ∃ a b, b < a ∧ b ≡ a [MOD h] ∧ a ∣ h*y-N ∧ b ∣ h*z-N := by
  constructor
  · rintro ⟨u,v,hu,hu1,hv,hp',_⟩
    have pos : N < h*u := by
      apply Nat.lt_of_mul_lt_mul_right (a := v)
      unfold Pair at hp'
      nlinarith
    have lt := Nat.mul_lt_mul_of_pos_left hu1 hh
    have lt' := Nat.mul_lt_mul_of_pos_left hyz hh
    have lt'' := Nat.mul_lt_mul_of_pos_left hv hh
    have p : (h*y-N)*(h*z-N) = N^2 :=
      (product hh (by omega) (by omega)).mp hp
    have p' : (h*u-N)*(h*v-N) = N^2 :=
      (product hh (by omega) (by omega)).mp hp'
    have div : h*u-N ∣ (h*y-N)*(h*z-N) := ⟨_,p.trans p'.symm⟩
    obtain ⟨r,b,hr,hb,hrb⟩ := Nat.dvd_mul.mp div
    have rc : Nat.Coprime h r := (hc.pow_right 2).of_dvd_right
      (hr.trans (show h*y-N ∣ N^2 from ⟨_,p.symm⟩))
    obtain ⟨a,hra⟩ := hr
    have hba : r*b < r*a := by omega
    refine ⟨a,b,Nat.lt_of_mul_lt_mul_left hba,?_,⟨r,by rw [hra,mul_comm]⟩,hb⟩
    apply Nat.ModEq.cancel_left_of_coprime rc
    apply Nat.ModEq.add_right_cancel' N
    rw [show r*b + N = h*u by omega,show r*a + N = h*y by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right h u)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right h y)).symm
  · rintro ⟨a,b,lt,con,ha,hb⟩
    exact spread hh hn hy hyz hp lt con ha hb

end ErdosStraus.CommonDivisor
