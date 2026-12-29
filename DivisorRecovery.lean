import UpstreamTarget
import Mathlib.Tactic.Ring

/-!
Recover both larger denominators from a divisor of the squared row product.
-/

namespace ErdosStraus.DivisorRecovery

/-- The divisibility and size conditions give both ordered denominators. The two linear identities retain the original certificate. -/
theorem recover {p x H u : ℕ}
    (row : H + p = 4*x) (lo : 0 < H) (hi : H < p)
    (cop : Nat.Coprime H (p*x)) (hu : 0 < u) (small : u < p*x)
    (fac : u ∣ (p*x)^2) (hit : H ∣ p*x + u) :
    ∃ y z : ℕ, H*y = p*x+u ∧ H*z = p*x+(p*x)^2/u ∧
      1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hp : 0 < p := lo.trans hi
  have hx : 0 < x := by omega
  let N := p*x
  let v := N^2/u
  have uv : u*v = N^2 := Nat.mul_div_cancel' fac
  have other : H ∣ N+v := by
    apply cop.dvd_of_dvd_mul_left
    change H ∣ N*(N+v)
    rw [mul_add, ← pow_two, ← uv, add_comm, ← add_mul]
    exact dvd_mul_of_dvd_left hit v
  obtain ⟨y, ey⟩ := hit
  obtain ⟨z, ez⟩ := other
  have nv : N < v := by
    apply Nat.lt_of_mul_lt_mul_left (a := u)
    rw [uv, pow_two]
    exact Nat.mul_lt_mul_of_pos_right small (hu.trans small)
  have xy : x < y := by
    apply Nat.lt_of_mul_lt_mul_left (a := H)
    rw [← ey]
    exact (Nat.mul_lt_mul_of_pos_right hi hx).trans (Nat.lt_add_of_pos_right hu)
  have yz : y < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := H)
    rw [← ey, ← ez]
    exact Nat.add_lt_add_left (lt_trans small nv) N
  have res : H*y*z = N*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left lo
    calc
      _ = H*y*(H*z) := by ring
      _ = (N+u)*(N+v) := by rw [← ey, ← ez]
      _ = N*(N+u+(N+v)) := by
        calc
          _ = N*(N+u+v) + u*v := by ring
          _ = _ := by rw [uv]; ring
      _ = _ := by change N*(p*x+u+(N+v)) = _; rw [ey, ez]; ring
  refine ⟨y,z,ey.symm,ez.symm,hx,xy,yz,(ErdosStraus.Upstream.crossMultiplyIff
    hp hx (hx.trans xy) ((hx.trans xy).trans yz)).mp ?_⟩
  calc
    _ = H*y*z + p*y*z := by rw [← row]; ring
    _ = _ := by rw [res]; dsimp [N]; ring

end ErdosStraus.DivisorRecovery
