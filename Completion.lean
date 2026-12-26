import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic

namespace ErdosStraus.Completion

def Equation (p X w z : ℕ) : Prop :=
  (4 : ℚ) / p = 1 / (X : ℚ) + 1 / ((p : ℚ) * w) + 1 / ((p : ℚ) * z)

def Test (p X w : ℕ) : Prop :=
  let d := (4*X-p)*w-X
  p < 4*X ∧ 2*X ≤ p ∧ 0 < d ∧ d ≤ X ∧ d ∣ w^2

variable {p X w z H d : ℕ}

private theorem cross (hp : 0 < p) (hx : 0 < X) (hw : 0 < w) (hz : 0 < z) :
    Equation p X w z ↔ 4*X*w*z = p*w*z + X*z + X*w := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hx' : (0 : ℚ) < X := by exact_mod_cast hx
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz
  unfold Equation
  constructor
  · intro e
    field_simp at e
    have eq : 4*(X : ℚ)*w*z = (p : ℚ)*w*z + (X : ℚ)*z + (X : ℚ)*w := by
      linarith only [e]
    exact_mod_cast eq
  · intro e
    have eq : 4*(X : ℚ)*w*z = (p : ℚ)*w*z + (X : ℚ)*z + (X : ℚ)*w := by
      exact_mod_cast e
    field_simp
    linarith only [eq]

private theorem cop (hp : p.Prime) (hn : ¬ p ∣ X) (h : H+p = 4*X) : H.Coprime X := by
  have gH := Nat.gcd_dvd_left H X
  have gX := Nat.gcd_dvd_right H X
  have gp : Nat.gcd H X ∣ p := (Nat.dvd_add_iff_right gH).mpr
    (by rw [h]; exact dvd_mul_of_dvd_right gX 4)
  exact ((hp.coprime_iff_not_dvd.mpr hn).coprime_dvd_left gp).eq_one_of_dvd gX

private theorem dcop (hc : H.Coprime X) (e : d+X = H*w) : d.Coprime H := by
  have gd := Nat.gcd_dvd_left d H
  have gh := Nat.gcd_dvd_right d H
  have gx : Nat.gcd d H ∣ X := (Nat.dvd_add_iff_right gd).mpr
    (by rw [e]; exact dvd_mul_of_dvd_left gh w)
  exact (hc.coprime_dvd_left gh).eq_one_of_dvd gx

/-- Necessity for a weakly ordered pair. Keep the same z throughout. -/
theorem necessary (hp : p.Prime) (hn : ¬ p ∣ X) (hx : 0 < X) (hw : 0 < w)
    (hwz : w ≤ z) (sol : Equation p X w z) :
    Test p X w ∧ ((4*X-p)*w-X)*z = X*w := by
  have hz := hw.trans_le hwz
  have E := (cross hp.pos hx hw hz).mp sol
  have hXw := Nat.mul_pos hx hw
  have hXz := Nat.mul_pos hx hz
  have hlt : p < 4*X :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right
      (show p*w*z < 4*X*w*z by omega))
  let H := 4*X-p
  have h : H+p = 4*X := Nat.sub_add_cancel hlt.le
  have E' : H*w*z = X*z + X*w := by
    rw [← h, add_mul, add_mul] at E
    omega
  have hlt' : X < H*w := Nat.lt_of_mul_lt_mul_right (show X*z < H*w*z by omega)
  let d := H*w-X
  have hd : 0 < d := Nat.sub_pos_of_lt hlt'
  have he : d+X = H*w := Nat.sub_add_cancel hlt'.le
  have dz : d*z = X*w := by
    rw [← he, add_mul] at E'
    omega
  have hdX : d ≤ X :=
    Nat.le_of_mul_le_mul_right (dz.le.trans (Nat.mul_le_mul_left X hwz)) hz
  have hb : H ≤ H*w := Nat.le_mul_of_pos_right H hw
  have hl : 2*X ≤ p := by omega
  have hc := dcop (cop hp hn h) he
  have hw2 : d ∣ H*w^2 := by
    refine ⟨w+z, ?_⟩
    rw [mul_add, dz, pow_two, ← mul_assoc, ← he, add_mul]
  exact ⟨⟨hlt, hl, hd, hdX, hc.dvd_of_dvd_mul_left hw2⟩, dz⟩

/-- Recover the unique z, with strict ordering and an explicit quotient. -/
theorem sufficient (hp : p.Prime) (hm : p % 4 = 1) (hw : 0 < w)
    (test : Test p X w) :
    let d := (4*X-p)*w-X
    let z := X*w/d
    X < p*w ∧ p*w < p*z ∧ Equation p X w z ∧
      ∀ t, w ≤ t → Equation p X w t → t = z := by
  let H := 4*X-p
  let d := H*w-X
  let z := X*w/d
  obtain ⟨hlt, hl, hd, hdX, hdw⟩ := test
  change 0 < d at hd
  change d ≤ X at hdX
  have hx : 0 < X := by omega
  have hn : ¬ p ∣ X := fun dvd => by have := Nat.le_of_dvd hx dvd; omega
  have he : d+X = H*w := Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_sub_pos hd))
  have h : H+p = 4*X := Nat.sub_add_cancel hlt.le
  have hdX' : d < X := by
    refine lt_of_le_of_ne hdX ?_
    intro eq
    have div : H ∣ X*2 := ⟨w, by omega⟩
    have := Nat.le_of_dvd (by decide : 0 < 2) ((cop hp hn h).dvd_of_dvd_mul_left div)
    omega
  have div : d ∣ X*w := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right d w)).mpr
    rw [← add_mul, he, mul_assoc, ← pow_two]
    exact dvd_mul_of_dvd_right hdw H
  have dz : d*z = X*w := Nat.mul_div_cancel' div
  have hwz : w < z := Nat.lt_of_mul_lt_mul_left
    (show d*w < d*z by rw [dz]; exact Nat.mul_lt_mul_of_pos_right hdX' hw)
  refine ⟨lt_of_lt_of_le (show X < p by omega) (Nat.le_mul_of_pos_right p hw),
    Nat.mul_lt_mul_of_pos_left hwz hp.pos, ?_, ?_⟩
  · apply (cross hp.pos hx hw (hw.trans hwz)).mpr
    rw [← h, add_mul, add_mul, ← he, add_mul, dz]
    omega
  · intro t hwt sol
    exact Nat.eq_of_mul_eq_mul_left hd ((necessary hp hn hx hw hwt sol).2.trans dz.symm)

theorem criterion (hp : p.Prime) (hm : p % 4 = 1) (hn : ¬ p ∣ X)
    (hx : 0 < X) (hw : 0 < w) :
    (∃ z, w ≤ z ∧ Equation p X w z) ↔ Test p X w := by
  constructor
  · rintro ⟨z, hwz, sol⟩
    exact (necessary hp hn hx hw hwz sol).1
  · intro test
    obtain ⟨_, lt, sol, _⟩ := sufficient hp hm hw test
    exact ⟨_, (Nat.lt_of_mul_lt_mul_left lt).le, sol⟩

/-- The fixed bound needs only p > 52 and w >= 3 after passing the test.
For the six classes the next theorem proves w >= 3 by congruences. -/
theorem sharp (hsize : 52 < p) (hw : 3 ≤ w) (test : Test p X w) :
    11*X ≤ 3*p+9 ∧ (11*X = 3*p+9 ↔ w = 3 ∧ (4*X-p)*w-X = 9) := by
  obtain ⟨hlt, _, hd, hdX, hdw⟩ := test
  have bound := Nat.le_of_dvd (show 0 < w^2 from pow_pos (by omega) 2) hdw
  by_cases h6 : 6 ≤ w
  · have := Nat.mul_le_mul_left (4*X-p) h6
    omega
  have cases : w = 3 ∨ w = 4 ∨ w = 5 := by omega
  rcases cases with rfl | rfl | rfl <;> simp only [pow_two] at bound <;> omega

/-- For the fixed bound alone, excluding w = 1,2 uses only mod 3 and mod 7. -/
theorem six (hp : p.Prime)
    (classes : p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨
      p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529)
    (hn : ¬ p ∣ X) (hx : 0 < X) (hw : 0 < w) (hwz : w ≤ z)
    (sol : Equation p X w z) :
    3 ≤ w ∧ 11*X ≤ 3*p+9 ∧ (11*X = 3*p+9 ↔ w = 3 ∧ (4*X-p)*w-X = 9) := by
  have hsize : 52 < p := by have := hp.one_lt; omega
  have h3 : p % 3 = 1 := by omega
  have h7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by omega
  clear classes
  have test := (necessary hp hn hx hw hwz sol).1
  have hlow : 3 ≤ w := by
    obtain ⟨hlt, _, hd, _, hdw⟩ := test
    have bound := Nat.le_of_dvd (show 0 < w^2 from pow_pos hw 2) hdw
    by_contra bad
    rcases (show w = 1 ∨ w = 2 by omega) with rfl | rfl
    · simp only [pow_two] at bound
      omega
    · have ne : (4*X-p)*2-X ≠ 3 := by
        intro h
        rw [h] at hdw
        exact (by decide : ¬ (3 : ℕ) ∣ 2^2) hdw
      simp only [pow_two] at bound
      omega
  exact ⟨hlow, sharp hsize hlow test⟩

/-- One off-table witness. No assertion here about the other rows. -/
theorem stress :
    ¬ 8 ∣ (1343502 : ℕ)^2 ∧ Test 5374009 1343510 43350 ∧
    1343510 < (5374009 : ℕ)*43350 ∧ (5374009 : ℕ)*43350 < 5374009*171297525 ∧
    Equation 5374009 1343510 43350 171297525 := by
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · unfold Test
    decide
  · apply (cross (by decide) (by decide) (by decide) (by decide)).mpr
    decide

#print axioms necessary
#print axioms sufficient
#print axioms criterion
#print axioms stress
#print axioms sharp
#print axioms six

end ErdosStraus.Completion
