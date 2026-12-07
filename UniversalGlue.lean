import Std

/-!
# Passing a decomposition to a multiple

The natural-number equality below is the cleared-denominator form of the
Erdos-Straus equation. Positivity is part of the statement, so zero
denominators cannot witness the existence predicate.
-/

namespace ErdosStraus.Universal

def Decomposition (n x y z : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (x * y + x * z + y * z)

theorem scale {n x y z k : Nat} (hk : 0 < k) (h : Decomposition n x y z) :
    Decomposition (k * n) (k * x) (k * y) (k * z) := by
  obtain ⟨hx, hy, hz, heq⟩ := h
  refine ⟨Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩
  calc
    4 * (k * x) * (k * y) * (k * z)
        = (k * k * k) * (4 * x * y * z) := by ac_rfl
    _ = (k * k * k) * (n * (x * y + x * z + y * z)) := by rw [heq]
    _ = (k * n) * ((k * x) * (k * y) + (k * x) * (k * z) + (k * y) * (k * z)) := by
        simp only [Nat.mul_add]
        ac_rfl

theorem fromDivisor {n d : Nat} (hn : 0 < n) (hd : d ∣ n)
    (h : ∃ x y z, Decomposition d x y z) :
    ∃ x y z, Decomposition n x y z := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨x, y, z, hxyz⟩ := h
  cases k with
  | zero => simp_all
  | succ j =>
    refine ⟨(j + 1) * x, (j + 1) * y, (j + 1) * z, ?_⟩
    rw [hk, Nat.mul_comm d]
    exact scale (Nat.zero_lt_succ j) hxyz

end ErdosStraus.Universal
