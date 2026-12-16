import DualTable
import Mathlib.Tactic.Positivity

/-! # Constructing donors and reading a target from their denominators

The label is the exact quotient of the two retained denominators' product
by the input times the first denominator. The transfer works for any
positive donor with integral label, including composite inputs.
-/

namespace ErdosStraus.DonorHeight
open ErdosStraus.Universal ErdosStraus.Upstream

variable {d f a n m g i L N u v w Y p h x : ℕ}

/-- The two linear relations give both the source equation and its label. -/
theorem donorOfParameters (hd : 0 < d) (hf : 0 < f) (ha : 0 < a)
    (hn : 0 < n) (hm : 0 < m) (hi : 0 < i) (hL : 0 < L)
    (first : n+g*m = 4*f*a*i) (second : i+d*a*n = g*L) :
    let N := d*n*m
    let u := f*i*L
    let v := d*f*a*n*L
    let w := d*f*a*m*i
    let Y := d*f*a^2
    Decomposition N u v w ∧ v*w = Y*N*u := by
  dsimp only
  refine ⟨⟨by positivity, by positivity, by positivity, ?_⟩, by ring⟩
  calc
    _ = (d*n*m)*(d*f^2*a*i*L)*((4*f*a*i)*L) := by ring
    _ = (d*n*m)*(d*f^2*a*i*L)*(n*L+m*(g*L)) := by rw [← first]; ring
    _ = _ := by rw [← second]; ring

/-- The label fixes the sum as well as the product of the last two denominators. -/
theorem labelSum (hN : 0 < N) (source : Decomposition N u v w)
    (label : v*w = Y*N*u) : 4*Y*u = v+w+Y*N := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hN source.1)
  calc
    _ = 4*u*(Y*N*u) := by ring
    _ = N*(u*v+u*w+v*w) := by rw [← label, ← mul_assoc (4*u), source.2.2.2]
    _ = _ := by rw [label]; ring

theorem labelProduct (hN : 0 < N) (source : Decomposition N u v w)
    (label : v*w = Y*N*u) : (u+v)*(u+w) = (4*Y+1)*u^2 := by
  calc
    _ = u^2+u*(v+w)+v*w := by ring
    _ = u^2+u*(v+w+Y*N) := by rw [label]; ring
    _ = _ := by rw [← labelSum hN source label]; ring

/-- The two conditions on an integral label yield the ordered rational target. -/
theorem orderedOfLabel (hp : p.Prime) (res : p % 4 = 1)
    (hh : 0 < h) (small : h < p) (shift : p+h = 4*x)
    (hit : Y ∣ x^2) (root : h ∣ 4*Y+1) : OrderedTarget p := by
  have hx : 0 < x := by omega
  have unit : h.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hdiv => small.not_ge (Nat.le_of_dvd hh hdiv)).symm
  have table : 4*(p*x) = p^2+p*h := by
    rw [show 4*(p*x) = p*(4*x) by ring, ← shift]; ring
  have factor : p^2*Y ∣ (p*x)^2 := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul_left _ hit
  have ok : h ∣ 4*(p^2*Y)+p^2 := by
    rw [show 4*(p^2*Y)+p^2 = p^2*(4*Y+1) by ring]
    exact dvd_mul_of_dvd_right root _
  have sol := DualTable.squareDivisorRecover hp.pos (Nat.mul_pos hp.pos hx)
    unit table (show p^2 ∣ p*(p*x) from ⟨x, by ring⟩) factor ok
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res hp.eq_one_or_self_of_dvd sol)

/-- Read the two transfer conditions directly from the denominators.
No coprimality between the source and the shift is required. -/
theorem orderedOfDonor (hp : p.Prime) (res : p % 4 = 1) (hh : 0 < h)
    (small : h < p) (shift : p+h = 4*x)
    (hN : 0 < N) (source : Decomposition N u v w)
    (integral : N*u ∣ v*w) (budget : v*w ∣ N*u*x^2)
    (pair : h*u^2 ∣ (u+v)*(u+w)) : OrderedTarget p := by
  obtain ⟨Y, hY⟩ := integral
  have label : v*w = Y*N*u := by rw [hY]; ring
  have hit : Y ∣ x^2 := by
    obtain ⟨k, hk⟩ := budget
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hN source.1) ?_⟩
    rw [hk, hY]; ring
  have root : h ∣ 4*Y+1 := by
    obtain ⟨k, hk⟩ := pair
    refine ⟨k, Nat.eq_of_mul_eq_mul_right (pow_pos source.1 2) ?_⟩
    rw [← labelProduct hN source label, hk]; ring
  exact orderedOfLabel hp res hh small shift hit root

/-- The common estimate for adjacent columns and their sum. -/
theorem adjacentBound {Q R e q : ℕ} (adj : Q*e+q*R = a) :
    4*(q*e)*(Q*R) ≤ a^2 := by
  have amgm (u v : ℕ) : 4*u*v ≤ (u+v)^2 := by
    rcases le_total u v with huv | hvu
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
      exact (Nat.le_add_right _ (k^2)).trans_eq (by ring)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hvu
      exact (Nat.le_add_right _ (k^2)).trans_eq (by ring)
  rw [← adj, show 4*(q*e)*(Q*R) = 4*(Q*e)*(q*R) by ring]
  exact amgm _ _

/-- Apply the same estimate to the neighboring pair, including a zero endpoint. -/
theorem adjacentPairBound {Q R Q' R' e q : ℕ}
    (adj : (Q+Q')*e+q*(R+R') = 2*a) :
    q*e*((Q+Q')*(R+R')) ≤ a^2 := by
  have bound := adjacentBound adj
  rw [show (2*a)^2 = 4*a^2 by ring, mul_assoc 4 (q*e)] at bound
  exact Nat.le_of_mul_le_mul_left bound (by decide : 0 < 4)

end ErdosStraus.DonorHeight
