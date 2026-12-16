import DualTable

/-! # Reserving a prime power on a single coordinate

An actual ratio close to a half turn can be corrected by the reserved
copies of the base. Conversely, every hit survives as a ratio in the
window after those copies are removed. The modulus may be composite.
-/

namespace ErdosStraus.OrbitReserve

open ErdosStraus.SignedRatios ErdosStraus.DualTable ErdosStraus.Universal

variable {t h K L Y u v i : ℕ}

/-- Actual ratios on the residual factor, expressed without modular division. -/
def Reaches (t h Y j : ℕ) : Prop :=
  ∃ u v : ℕ, u*v ∣ Y ∧ u ≡ h^j*v [MOD t]

/-- Either orientation of a pair is allowed, so a one-sided window suffices. -/
def Window (t h K L Y : ℕ) : Prop :=
  ∃ i ≤ L, Reaches t h Y (K+i)

/-- The shifted congruence is exactly an additive condition. -/
theorem offsetIff (turn : t ∣ h^K+1) :
    u ≡ h^(K+i)*v [MOD t] ↔ t ∣ u+h^i*v := by
  have zero : h^(K+i)*v+h^i*v ≡ 0 [MOD t] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [pow_add, show h^K*h^i*v+h^i*v = (h^K+1)*(h^i*v) by ring]
    exact turn.trans (Nat.dvd_mul_right _ _)
  constructor
  · intro eq
    exact Nat.modEq_zero_iff_dvd.mp ((eq.add_right _).trans zero)
  · intro hit
    exact Nat.ModEq.add_right_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr hit).trans zero.symm)

/-- The correction uses only reserved occurrences, even if h still divides Y. -/
theorem restore (turn : t ∣ h^K+1) (small : i ≤ L) (budget : u*v ∣ Y)
    (offset : u ≡ h^(K+i)*v [MOD t]) :
    u*(h^i*v) ∣ h^L*Y ∧ t ∣ u+h^i*v := by
  refine ⟨?_, (offsetIff turn).mp offset⟩
  rw [show u*(h^i*v) = h^i*(u*v) by ring]
  exact mul_dvd_mul (pow_dvd_pow h small) budget

theorem hitOfWindow (turn : t ∣ h^K+1) (win : Window t h K L Y) :
    Hit t (h^L*Y) := by
  obtain ⟨i, small, u, v, budget, offset⟩ := win
  exact ⟨u, h^i*v, restore turn small budget offset⟩

private theorem windowOfSplit {a b : ℕ} (turn : t ∣ h^K+1) (cop : t.Coprime h)
    (order : a ≤ b) (small : b ≤ L) (budget : u*v ∣ Y)
    (hit : t ∣ h^a*u+h^b*v) : Window t h K L Y := by
  refine ⟨b-a, by omega, u, v, budget, (offsetIff turn).mpr ?_⟩
  apply (cop.pow_right a).dvd_of_dvd_mul_left
  rwa [Nat.mul_add, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le order]

/-- Removing any prescribed power of a prime costs at most its exponent
in orbit distance. The prime may also occur in the residual factor. -/
theorem hitIffWindow (prime : h.Prime) (positive : 0 < Y) (cop : t.Coprime h)
    (turn : t ∣ h^K+1) : Hit t (h^L*Y) ↔ Window t h K L Y := by
  refine ⟨?_, hitOfWindow turn⟩
  rintro ⟨x, y, budget, sum⟩
  obtain ⟨m, n, left, right, total⟩ := exists_dvd_and_dvd_of_dvd_mul budget
  obtain ⟨r, u, rm, un, numer⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show x ∣ m*n from ⟨y, total.symm⟩)
  obtain ⟨s, ms⟩ := rm
  obtain ⟨v, nv⟩ := un
  have hx := Nat.pos_of_mul_pos_right
    (Nat.pos_of_dvd_of_pos budget (Nat.mul_pos (pow_pos prime.pos L) positive))
  have denom : y = s*v := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [total, ms, nv, numer]
    ring
  rw [ms] at left
  rw [nv] at right
  obtain ⟨a, sa, ra⟩ := (Nat.dvd_prime_pow prime).mp ((Nat.dvd_mul_right r s).trans left)
  obtain ⟨b, sb, rb⟩ := (Nat.dvd_prime_pow prime).mp ((Nat.dvd_mul_left s r).trans left)
  rw [numer, denom, ra, rb] at sum
  rcases le_total a b with ord | ord
  · exact windowOfSplit turn cop ord sb right sum
  · rw [Nat.add_comm] at sum
    rw [Nat.mul_comm] at right
    exact windowOfSplit turn cop ord sa right sum

/-- The reflected offset can be used by exchanging numerator and denominator. -/
theorem reflectOffset (turn : t ∣ h^K+1) (bound : i ≤ K)
    (reach : Reaches t h Y (K-i)) : Reaches t h Y (K+i) := by
  obtain ⟨u, v, budget, offset⟩ := reach
  refine ⟨v, u, by rwa [Nat.mul_comm], (offsetIff turn).mpr ?_⟩
  apply Nat.modEq_zero_iff_dvd.mp
  apply ((offset.mul_left (h^i)).add_left v).trans
  rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le bound,
    show v+h^K*v = (h^K+1)*v by ring]
  exact Nat.modEq_zero_iff_dvd.mpr (turn.trans (Nat.dvd_mul_right _ _))

/-- Every miss forces actual values on both sides of zero and no values
on either side of the half turn. No exact-order hypothesis is needed. -/
theorem twoRuns (turn : t ∣ h^K+1) (stock : h^L ∣ Y) (size : L ≤ K)
    (miss : ¬ Hit t (h^L*Y)) (small : i ≤ L) :
    Reaches t h Y i ∧ Reaches t h Y (2*K-i) ∧
      ¬ Reaches t h Y (K+i) ∧ ¬ Reaches t h Y (K-i) := by
  have avail := (pow_dvd_pow h small).trans stock
  have absent : ¬ Reaches t h Y (K+i) := fun r => miss (hitOfWindow turn ⟨i, small, r⟩)
  refine ⟨⟨h^i, 1, by simpa using avail, by rw [Nat.mul_one]⟩,
    ⟨1, h^i, by simpa using avail, ?_⟩, absent,
    fun r => absent (reflectOffset turn (small.trans size) r)⟩
  rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ 2*K), two_mul, pow_add]
  have zero := Nat.modEq_zero_iff_dvd.mpr turn
  have other := zero.mul_right (h^K)
  rw [Nat.add_mul, Nat.one_mul, Nat.zero_mul] at other
  exact Nat.ModEq.add_right_cancel' (h^K) (by
    rw [Nat.add_comm 1]
    exact zero.trans other.symm)

/-- On this coordinate the reduced window and completion of the
prescribed first denominator are equivalent. -/
theorem windowIffCompletion {p d : ℕ} (prime : h.Prime) (positive : 0 < Y)
    (cop : t.Coprime h) (turn : t ∣ h^K+1) (hp : 0 < p) (unit : t.Coprime d)
    (table : 4*(h^L*Y) = d^2+p*t) (integral : d^2 ∣ p*(h^L*Y)) :
    Window t h K L Y ↔ ∃ y z, Decomposition p (p*(h^L*Y)/d^2) y z := by
  have pos := Nat.mul_pos (pow_pos prime.pos L) positive
  exact (hitIffWindow prime positive cop turn).symm.trans
    ((hitIffRoot pos unit table).trans (rootIffCompletion hp pos unit table integral))

end ErdosStraus.OrbitReserve
