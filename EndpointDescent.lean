import ReducedDefect
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# A smaller Type II endpoint, including failed tests

No factor of the original prime is chosen here. An endpoint and a side
of its inverse table are input data. An exact equivalence propagates
failure after the indicated checks. Existence of a passing endpoint is
a separate question.
-/

namespace ErdosStraus.EndpointDescent

variable {p q B z w J R H : ℕ}

/-- A test at endpoint q with the prescribed multiple of four z. -/
def Pass (q z : ℕ) : Prop := 4 * z ∣ (q + 1) ^ 2

private theorem unitOfInverse {a b m : ℕ} (h : a * b ≡ 1 [MOD m]) :
    m.Coprime a := by
  apply Nat.eq_one_of_dvd_one
  exact (h.dvd_iff (Nat.gcd_dvd_left m a)).mp
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right m a) b)

private theorem negSquare {a b m : ℕ} (x : 4 ∣ a) (y : 4 ∣ b) (h : m ∣ a + b) :
    4 * m ∣ a ^ 2 ↔ 4 * m ∣ b ^ 2 := by
  have u : 4 * m ∣ a ^ 2 + a * b := by
    rw [show a ^ 2 + a * b = a * (a + b) by ring]
    exact Nat.mul_dvd_mul x h
  have v : 4 * m ∣ b ^ 2 + a * b := by
    rw [show b ^ 2 + a * b = b * (a + b) by ring]
    exact Nat.mul_dvd_mul y h
  constructor
  · intro d
    exact (Nat.dvd_add_iff_left ((Nat.dvd_add_iff_right d).mpr u)).mpr v
  · intro d
    exact (Nat.dvd_add_iff_left ((Nat.dvd_add_iff_right d).mpr v)).mpr u

/-- Either representative J + 1 = ±(B - 1) modulo z works.
The determinant is the same for the remainder and the inverse side. -/
theorem folded (four : 4 ∣ z) (det : z * w = q * B + 1)
    (res : q % 4 = 3) (big : 1 < B) (choice : J + 2 = B ∨ J + B = z) :
    Pass q z ↔ Pass J z := by
  have eq : q + 1 + q * (B - 1) = z * w := by
    have t : q * (B - 1) + q = q * B := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right q (by omega))]
    omega
  have div : z ∣ q + 1 + q * (B - 1) := ⟨w, eq⟩
  have x : 4 ∣ q + 1 := by omega
  have y : 4 ∣ q * (B - 1) := (Nat.dvd_add_iff_right x).mpr (dvd_trans four div)
  have cop : z.Coprime q := by
    apply Nat.eq_one_of_dvd_one
    have hz : z.gcd q ∣ q * B + 1 :=
      det ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left z q) w
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right z q) B)).mpr hz
  have cp4 : Nat.Coprime 4 q := cop.of_dvd_left four
  have y' : 4 ∣ B - 1 := cp4.dvd_of_dvd_mul_left y
  have cp : (4 * z).Coprime (q ^ 2) := (cp4.mul_left cop).pow_right 2
  unfold Pass
  rw [negSquare x y div, mul_pow, cp.dvd_mul_left]
  rcases choice with h | h
  · rw [show B - 1 = J + 1 by omega]
  · exact negSquare y' (by omega) (by rw [show B - 1 + (J + 1) = z by omega])

/-- Folding to the nearer representative cuts the endpoint by more than half. -/
theorem bounds (four : 4 ∣ z) (res : B % 4 = 1) (big : 1 < B)
    (upper : B < z) (small : z < q) (fold : J = min (B - 2) (z - B)) :
    J % 4 = 3 ∧ 3 ≤ J ∧ 2 * (J + 1) ≤ z ∧ 2 * J < q ∧
    (J + 2 = B ∨ J + B = z) := by
  omega

private theorem shiftOne : (J + 1) ^ 2 ≡ 1 [MOD J] := by
  rw [show (J + 1) ^ 2 = 1 + J * (J + 2) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem divBound (hj : 3 ≤ J) (half : 2 * (J + 1) ≤ z) :
    (J + 1) ^ 2 < J * z := by nlinarith

/-- When the parent succeeds the inverse is a small exact quotient.
In particular, failing any of these preliminary checks suffices to reject it. -/
theorem smallInverse (hj : 3 ≤ J) (half : 2 * (J + 1) ≤ z) (hit : Pass J z) :
    ∃ R, 0 < R ∧ R < J ∧ 4 ∣ R ∧ z * R ≡ 1 [MOD J] ∧ z * R = (J + 1) ^ 2 := by
  obtain ⟨a, e⟩ := hit
  have ex : z * (4 * a) = (J + 1) ^ 2 := by rw [e]; ring
  have pos : 0 < z * (4 * a) := by rw [ex]; positivity
  have lt : 4 * a < J := by
    apply Nat.lt_of_mul_lt_mul_left (a := z)
    rw [ex, Nat.mul_comm z J]
    exact divBound hj half
  exact ⟨4 * a, Nat.pos_of_mul_pos_left pos, lt, Nat.dvd_mul_right _ _,
    ex.symm ▸ (shiftOne (J := J)), ex⟩

theorem exactIff (hj : 3 ≤ J) (half : 2 * (J + 1) ≤ z)
    (small : R < J) (four : 4 ∣ R) (inv : z * R ≡ 1 [MOD J]) :
    Pass J z ↔ z * R = (J + 1) ^ 2 := by
  constructor
  · intro h
    obtain ⟨r, _, lt, _, m, he⟩ := smallInverse hj half h
    have hr : R ≡ r [MOD J] :=
      Nat.ModEq.cancel_left_of_coprime (unitOfInverse inv) (inv.trans m.symm)
    rw [hr.eq_of_lt_of_lt small lt, he]
  · intro h
    unfold Pass
    rw [← h, Nat.mul_comm z R]
    exact Nat.mul_dvd_mul four dvd_rfl

private theorem quotient {d : ℕ} (hj : 1 < J) (hd : 0 < d)
    (eq : d * H = (J + 1) ^ 2) :
    H / J = (J + 2) / d := by
  apply Nat.div_eq_of_lt_le
  · have a := Nat.div_mul_le_self (J + 2) d
    have b := Nat.mul_le_mul_right J a
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith
  · have a : J + 2 < ((J + 2) / d + 1) * d := by
      rw [← Nat.div_lt_iff_lt_mul hd]
      omega
    have b := Nat.mul_le_mul_right J a
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    nlinarith

/-- The matched quotients transfer both success and failure.
No assumption that z or J is a divisor of the other coordinate is made. -/
theorem step (hj : 3 ≤ J) (half : 2 * (J + 1) ≤ z) (fz : 4 ∣ z)
    (pos : 0 < R) (small : R < J) (four : 4 ∣ R) (inv : z * R ≡ 1 [MOD J]) :
    Pass J z ↔ z / J = (J + 2) / R ∧ Pass J R := by
  rw [exactIff hj half small four inv]
  constructor
  · intro h
    refine ⟨quotient (by omega) pos (by rw [Nat.mul_comm, h]), ?_⟩
    unfold Pass
    rw [← h]
    exact Nat.mul_dvd_mul fz dvd_rfl
  · rintro ⟨div, a, e⟩
    have ex : R * (4 * a) = (J + 1) ^ 2 := by rw [e]; ring
    have hr : R * z ≡ 1 [MOD J] := by rw [Nat.mul_comm]; exact inv
    have hm : R * (4 * a) ≡ 1 [MOD J] := by rw [ex]; exact shiftOne
    have same : z % J = (4 * a) % J :=
      Nat.ModEq.cancel_left_of_coprime (unitOfInverse hr) (hr.trans hm.symm)
    have ds := quotient (by omega) pos ex
    have he : z = 4 * a := by
      calc
        z = z % J + J * (z / J) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [same, div, ← ds, Nat.mod_add_div]
    rw [Nat.mul_comm z R, he, ex]

/-- The parallel check is exact: the second congruence uses another
endpoint smaller than the original input in the intended application. -/
theorem paired (hj : 3 ≤ J) (half : 2 * (J + 1) ≤ z)
    (small : R < J) (four : 4 ∣ R) (inv : z * R ≡ 1 [MOD J]) :
    Pass J z ↔ z * (J + 2 + R) ≡ 1 [MOD z + J] := by
  rw [exactIff hj half small four inv]
  have aux : (J + 1) ^ 2 + z * (J + 2) ≡ 1 [MOD z + J] := by
    rw [show (J + 1) ^ 2 + z * (J + 2) = 1 + (z + J) * (J + 2) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [show z * (J + 2 + R) = z * R + z * (J + 2) by ring]
  constructor
  · intro h
    rw [h]
    exact aux
  · intro h
    have dual : z * R ≡ (J + 1) ^ 2 [MOD z + J] :=
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h.trans aux.symm)
    have cop : J.Coprime (z + J) := Nat.coprime_add_self_right.mpr (unitOfInverse inv)
    have both := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨inv.trans shiftOne.symm, dual⟩
    have db := divBound hj half
    exact both.eq_of_lt_of_lt (by nlinarith) (by nlinarith)

/-- Transfer across the smaller endpoint in both directions. -/
theorem descent (fz : 4 ∣ z) (det : z * w = q * B + 1) (res : q % 4 = 3)
    (big : 1 < B) (choice : J + 2 = B ∨ J + B = z)
    (hj : 3 ≤ J) (half : 2 * (J + 1) ≤ z) (pos : 0 < R)
    (small : R < J) (four : 4 ∣ R) (inv : z * R ≡ 1 [MOD J]) :
    Pass q z ↔ z / J = (J + 2) / R ∧ Pass J R :=
  (folded fz det res big choice).trans (step hj half fz pos small four inv)

/-- The two congruences suffice to construct the three strictly ordered
denominators at p. No claim of universal supply is made. -/
theorem orderedOfPair (hp : p.Prime) (hr : p % 4 = 1) (hq : 0 < q)
    (fz : 4 ∣ z) (hit : q ∣ p + z ∨ q ∣ p * z + 1)
    (det : z * w = q * B + 1) (res : q % 4 = 3)
    (big : 1 < B) (choice : J + 2 = B ∨ J + B = z)
    (hj : 3 ≤ J) (half : 2 * (J + 1) ≤ z)
    (small : R < J) (four : 4 ∣ R) (inv : z * R ≡ 1 [MOD J])
    (other : z * (J + 2 + R) ≡ 1 [MOD z + J]) :
    ErdosStraus.Upstream.OrderedTarget p :=
  ErdosStraus.ReducedDefect.ordered hp hr hq (by omega) fz hit
    ((folded fz det res big choice).mpr ((paired hj half small four inv).mpr other))

end ErdosStraus.EndpointDescent
