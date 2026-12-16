import PellBridge

/-!
# Two fixed quadratic equations with a common divisor condition

The two orders of the coefficients in PellBridge are encoded by which
one of the coordinates is a specified multiple of the other. The
multiplier is determined by the two equations and the chosen coordinates.
-/

namespace ErdosStraus.PellIncidence

open ErdosStraus.PellBridge ErdosStraus.Upstream

/-- The two equations do not depend on which equality in the final
disjunction holds. All four coordinates are strictly positive. -/
def HasIncidence (p : ℕ) : Prop :=
  ∃ e F B R S V W : ℕ, Squarefree e ∧ Squarefree F ∧ Squarefree B ∧
    e % 4 = 3 ∧ 0 < R ∧ 0 < S ∧ 0 < V ∧ 0 < W ∧
    e * F * R ^ 2 = B * S ^ 2 + 1 ∧ e * B * V ^ 2 = F * W ^ 2 + p ∧
    R.gcd V % 2 = 1 ∧ (R = R.gcd V * W ∨ V = R.gcd V * S)

/-- A common divisor of L and M has its square dividing the constant. -/
theorem primitive {c e f L M δ : ℕ}
    (hs : Squarefree δ) (eq : c * e * L ^ 2 = f * M ^ 2 + δ) :
    L.Coprime M := by
  let g := L.gcd M
  have hL : g * g ∣ c * e * L ^ 2 := by
    rw [sq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) _
  have hM : g * g ∣ f * M ^ 2 := by
    rw [sq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) _
  rw [eq] at hL
  have hδ : g * g ∣ δ := (Nat.dvd_add_iff_right hM).mpr hL
  exact Nat.isUnit_iff.mp (hs g hδ)

/-- The hidden divisor is uniquely determined by the positive coordinates. -/
theorem recoverGcd {L M u : ℕ} (hit : u ∣ L) (cop : L.Coprime M) :
    L.gcd (u * M) = u := by
  obtain ⟨b, rfl⟩ := hit
  have hb := (Nat.coprime_mul_iff_left.mp cop).2
  rw [Nat.gcd_mul_left, hb.gcd_eq_one, Nat.mul_one]

/-- A zero gap would make e divide 1 or a prime congruent to 1 modulo 4. -/
theorem positiveGap {p c e f u M t ε : ℕ} (hp : p.Prime) (hr : p % 4 = 1)
    (hε : ε = 1 ∨ ε = p) (he : e % 4 = 3)
    (second : e * f * (u * M) ^ 2 = c * t ^ 2 + ε) : 0 < t := by
  by_contra! bad
  have hd : e ∣ ε :=
    ⟨f * (u * M) ^ 2, by simpa [show t = 0 by omega, mul_assoc] using second.symm⟩
  rcases hε with rfl | rfl
  · have := Nat.dvd_one.mp hd
    omega
  · rcases hp.eq_one_or_self_of_dvd e hd with h | h <;> omega

/-- The incidence condition is equivalent to the simultaneous equations
with a specified divisor in PellBridge. -/
theorem quadraticsIffIncidence {p : ℕ} (hp : p.Prime) (hr : p % 4 = 1) :
    HasQuadratics p ↔ HasIncidence p := by
  constructor
  · rintro ⟨δ, ε, c, e, f, u, L, M, t, pattern, hc, he, hf, he3, hu, hit, first, second⟩
    have hε : ε = 1 ∨ ε = p := by omega
    have hδ : δ = 1 ∨ δ = p := by omega
    have ht := positiveGap hp hr hε he3 second
    have squarefree : Squarefree δ := by
      rcases hδ with rfl | rfl
      · exact squarefree_one
      · exact hp.squarefree
    have gcd := recoverGcd hit (primitive squarefree first)
    have hL : 0 < L := by
      by_contra! bad
      simp [show L = 0 by omega] at first
      omega
    have hM : 0 < M := by
      by_contra! bad
      simp [show M = 0 by omega] at second
      omega
    have hum : 0 < u * M := Nat.mul_pos (by omega) hM
    rcases pattern with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨e, f, c, u * M, t, L, M, he, hf, hc, he3, hum, ht, hL, hM,
        second, ?_, ?_, Or.inl ?_⟩
      · rw [Nat.mul_comm e c, first]
      · rw [Nat.gcd_comm, gcd, hu]
      · rw [Nat.gcd_comm, gcd]
    · refine ⟨e, c, f, L, M, u * M, t, he, hc, hf, he3, hL, hM, hum, ht,
        ?_, second, ?_, Or.inr ?_⟩
      · rw [Nat.mul_comm e c, first]
      · rw [gcd, hu]
      · rw [gcd]
  · rintro ⟨e, F, B, R, S, V, W, he, hF, hB, he3, _, _, _, _, left, right, odd, inc⟩
    rcases inc with h | h
    · refine ⟨p, 1, B, e, F, R.gcd V, V, W, S, Or.inl ⟨rfl, rfl⟩, hB, he, hF, he3,
        odd, Nat.gcd_dvd_right R V, ?_, ?_⟩
      · rw [Nat.mul_comm B e, right]
      · rw [← h, left]
    · refine ⟨1, p, F, e, B, R.gcd V, R, S, W, Or.inr ⟨rfl, rfl⟩, hF, he, hB, he3,
        odd, Nat.gcd_dvd_left R V, ?_, ?_⟩
      · rw [Nat.mul_comm F e, left]
      · rw [← h, right]

/-- The criterion at one prime has the ordered rational conclusion. -/
theorem orderedIffIncidence {p : ℕ} (hp : p.Prime) (hr : p % 4 = 1) :
    OrderedTarget p ↔ HasIncidence p :=
  (orderedIffQuadratics hp hr).trans (quadraticsIffIncidence hp hr)

/-- Existence in this criterion is equivalent to the universal assertion. -/
theorem upstreamIffIncidence :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
    (∀ p : ℕ, p.Prime → p % 4 = 1 → HasIncidence p) := by
  rw [upstreamIffQuadratics]
  constructor
  · intro h p hp hr
    exact (quadraticsIffIncidence hp hr).mp (h p hp hr)
  · intro h p hp hr
    exact (quadraticsIffIncidence hp hr).mpr (h p hp hr)

end ErdosStraus.PellIncidence
