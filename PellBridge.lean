import FiveEquivalence
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover both denominator patterns from two quadratic equations

The squarefree parameters in a search can be relaxed for reconstruction.
Only the exclusion of a factor of four in c is used here. Divisibility
of L by u is essential in the construction of the common multiplier.
-/

namespace ErdosStraus.PellBridge

open ErdosStraus.Universal ErdosStraus.Upstream

private theorem squareModFour (x : ℕ) : x ^ 2 % 4 = x % 2 := by
  have h := Nat.mod_lt x (by decide : 0 < 4)
  have cases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases cases with h0 | h1 | h2 | h3
  · rw [h0]; omega
  · rw [h1]; omega
  · rw [h2]; omega
  · rw [h3]; omega

private theorem sameParity {x y c : ℕ} (hc : ¬ 4 ∣ c)
    (h : (c * x ^ 2) % 4 = (c * y ^ 2) % 4) :
    x % 2 = y % 2 := by
  rw [Nat.mul_mod, Nat.mul_mod c (y ^ 2), squareModFour, squareModFour] at h
  by_contra bad
  apply hc
  apply Nat.dvd_of_mod_eq_zero
  have cases : (x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0) := by
    omega
  rcases cases with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simpa [hx, hy] using h.symm
  · simpa [hx, hy] using h

/-- Both coefficient orders give explicit natural denominators. -/
theorem denominators {p δ ε c a b d T : ℕ}
    (hp : p = δ * ε) (hδ : 0 < δ) (hε : 0 < ε)
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (box : 4 * c * a * d = δ * T + ε) (sum : b * T = a + d) :
    Decomposition p (δ * c * a * d) (ε * c * a * b) (ε * c * d * b) := by
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = (δ * ε ^ 2 * c ^ 2 * a * b * d) * (b * (4 * c * a * d)) := by ring
    _ = (δ * ε ^ 2 * c ^ 2 * a * b * d) * (δ * (b * T) + ε * b) := by
      rw [box]
      ring
    _ = _ := by rw [sum, hp]; ring

/-- The quadratic equations force the parity and positivity needed to
halve the two coordinates. No separate bound on t is assumed. -/
theorem recover {δ ε c e f u L M t : ℕ}
    (hδ : δ % 4 = 1) (hε : ε % 4 = 1) (hc : ¬ 4 ∣ c)
    (he : e % 4 = 3) (hu : u % 2 = 1) (hit : u ∣ L)
    (first : c * e * L ^ 2 = f * M ^ 2 + δ)
    (second : e * f * (u * M) ^ 2 = c * t ^ 2 + ε) :
    ∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ L = u * b ∧ d = a + t ∧
      b * (e * u ^ 2) = a + d ∧ 4 * c * a * d = δ * (e * u ^ 2) + ε := by
  let T := e * u ^ 2
  let X := e * u * L
  have eq : c * X ^ 2 = c * t ^ 2 + (δ * T + ε) := by
    calc
      _ = (c * e * L ^ 2) * T := by unfold X T; ring
      _ = e * f * (u * M) ^ 2 + δ * T := by rw [first]; unfold T; ring
      _ = _ := by rw [second]; ring
  have hT : T % 4 = 3 := by
    unfold T
    rw [Nat.mul_mod, he, squareModFour, hu]
  have hsum : (δ * T + ε) % 4 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hδ, hT, hε]
  have parity : X % 2 = t % 2 := by
    apply sameParity hc
    rw [eq, Nat.add_mod, hsum, Nat.add_zero, Nat.mod_mod]
  have lt : t < X := by
    by_contra! bad
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left bad 2)
    omega
  let a := (X - t) / 2
  let d := (X + t) / 2
  have ha : 0 < a := by unfold a; omega
  have hd : d = a + t := by unfold a d; omega
  have hX : X = a + d := by unfold a d; omega
  obtain ⟨b, hb⟩ := hit
  have sum : b * T = a + d := by
    rw [← hX]
    unfold T X
    rw [hb]
    ring
  have pos : 0 < b := by
    by_contra! bad
    rw [show b = 0 by omega, Nat.zero_mul] at sum
    omega
  have product : 4 * c * a * d + c * t ^ 2 = c * X ^ 2 := by
    rw [hX, hd]
    ring
  refine ⟨a, b, d, ha, pos, by omega, hb, hd, sum, ?_⟩
  change 4 * c * a * d = δ * T + ε
  omega

/-- The ordered rational conclusion of the upstream conjecture at a
prime supplied with the two equations and the common divisor condition. -/
theorem orderedOfQuadratics {p δ ε c e f u L M t : ℕ}
    (hp : p.Prime) (hr : p % 4 = 1)
    (pattern : (δ = p ∧ ε = 1) ∨ (δ = 1 ∧ ε = p))
    (hc : Squarefree c) (he : e % 4 = 3) (hu : u % 2 = 1) (hit : u ∣ L)
    (first : c * e * L ^ 2 = f * M ^ 2 + δ)
    (second : e * f * (u * M) ^ 2 = c * t ^ 2 + ε) :
    OrderedTarget p := by
  have hc4 : ¬ 4 ∣ c := fun h => by
    have hu2 := hc 2 (show 2 * 2 ∣ c from h)
    exact (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp hu2)
  have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => hc4 (h ▸ dvd_zero _)
  have hδ : δ % 4 = 1 := by omega
  have hε : ε % 4 = 1 := by omega
  have hprod : p = δ * ε := by
    rcases pattern with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  obtain ⟨a, b, d, ha, hb, hd, _, _, sum, box⟩ :=
    recover hδ hε hc4 he hu hit first second
  have dec := denominators hprod (by omega) (by omega) hcpos ha hb hd box sum
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors hr hp.eq_one_or_self_of_dvd dec)

/-- The two equations must use the same variables, in particular the
same square factors. All three coefficients may be taken squarefree. -/
def HasQuadratics (p : ℕ) : Prop :=
  ∃ δ ε c e f u L M t : ℕ, ((δ = p ∧ ε = 1) ∨ (δ = 1 ∧ ε = p)) ∧
    Squarefree c ∧ Squarefree e ∧ Squarefree f ∧ e % 4 = 3 ∧ u % 2 = 1 ∧
    u ∣ L ∧ c * e * L ^ 2 = f * M ^ 2 + δ ∧ e * f * (u * M) ^ 2 = c * t ^ 2 + ε

private theorem sumSquare (a d : ℕ) :
    ∃ t : ℕ, (a + d) ^ 2 = t ^ 2 + 4 * a * d := by
  rcases le_total a d with h | h
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    exact ⟨t, by rw [ht]; ring⟩
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    exact ⟨t, by rw [ht]; ring⟩

/-- A square in the original coefficient can be moved into all three
integer factors before taking the other two squarefree parts. -/
theorem ofBox {p δ ε k A B D T : ℕ}
    (hr : p % 4 = 1) (hk : 0 < k)
    (pattern : (δ = p ∧ ε = 1) ∨ (δ = 1 ∧ ε = p))
    (box : 4 * k * A * D = δ * T + ε) (sum : B * T = A + D) :
    HasQuadratics p := by
  have hδ : δ % 4 = 1 := by omega
  have hε : ε % 4 = 1 := by omega
  have hT : T % 4 = 3 := by
    have h : (δ * T + ε) % 4 = 0 := by
      rw [← box, show 4 * k * A * D = 4 * (k * A * D) by ring]
      exact Nat.mul_mod_right _ _
    rw [Nat.add_mod, Nat.mul_mod, hδ, hε, one_mul, Nat.mod_mod] at h
    omega
  obtain ⟨c, s, _, _, sk, hc⟩ := Nat.sq_mul_squarefree_of_pos hk
  obtain ⟨e, u, _, _, ue, he⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < T)
  have mod : (u % 2 * (e % 4)) % 4 = 3 := by
    rw [← ue, Nat.mul_mod, squareModFour] at hT
    exact hT
  have hu : u % 2 = 1 := by
    by_contra bad
    rw [show u % 2 = 0 by omega, zero_mul] at mod
    contradiction
  have he3 : e % 4 = 3 := by simpa [hu] using mod
  obtain ⟨t, ht⟩ := sumSquare (s * A) (s * D)
  let L := u * (s * B)
  let K := c * e * L ^ 2
  have key : K * T = c * t ^ 2 + (δ * T + ε) := by
    calc
      _ = c * (s * (B * T)) ^ 2 := by unfold K L; rw [← ue]; ring
      _ = c * (s * A + s * D) ^ 2 := by rw [sum, Nat.mul_add]
      _ = c * t ^ 2 + 4 * (s ^ 2 * c) * A * D := by rw [ht]; ring
      _ = _ := by rw [sk, box]
  have gt : δ < K := by
    by_contra! bad
    have := Nat.mul_le_mul_right T bad
    omega
  obtain ⟨f, M, _, _, mf, hf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.sub_pos_of_lt gt)
  have first : K = f * M ^ 2 + δ := by rw [Nat.mul_comm f, mf]; omega
  refine ⟨δ, ε, c, e, f, u, L, M, t, pattern, hc, he, hf, he3, hu,
    ⟨s * B, rfl⟩, first, ?_⟩
  have expanded : K * T = e * f * (u * M) ^ 2 + δ * T := by
    rw [first, ← ue]
    ring
  omega

open ErdosStraus.BoundedShift

/-- Exact equivalence at a single prime, including both patterns. -/
theorem orderedIffQuadratics {p : ℕ} (hp : p.Prime) (hr : p % 4 = 1) :
    OrderedTarget p ↔ HasQuadratics p := by
  constructor
  · intro ordered
    obtain ⟨X, H, pos, small, step, hit⟩ := (orderedIffHit hp hr).mp ordered
    have unit := shiftUnit hp hr step small
    obtain ⟨a, b, k, fac, test⟩ :=
      (hitIffSplit hp step (Nat.coprime_mul_iff_right.mp unit).2).mp hit
    have hk : 0 < k := Nat.pos_of_mul_pos_left (by rw [← fac]; omega : 0 < a * b * k)
    rcases test with additive | quadratic
    · obtain ⟨B, eq⟩ := additive
      apply ofBox (A := a) (D := b) (B := B) (T := H) hr hk
        (Or.inr ⟨rfl, rfl⟩)
      · calc
          _ = 4 * X := by rw [fac]; ring
          _ = _ := by rw [step]; ring
      · rw [eq]; ring
    · obtain ⟨d, hd⟩ := ErdosStraus.FiveEquivalence.scaledTest step fac quadratic
      obtain ⟨T, hT⟩ := quadratic
      apply ofBox (A := a) (D := d) (B := b) (T := T) hr hk
        (Or.inl ⟨rfl, rfl⟩)
      · apply Nat.eq_of_mul_eq_mul_left pos
        calc
          _ = 4 * k * a * (H * d) := by ring
          _ = p * (4 * a ^ 2 * k) + 4 * X := by rw [← hd, fac]; ring
          _ = p * (4 * a ^ 2 * k + 1) + H := by rw [step]; ring
          _ = _ := by rw [hT]; ring
      · apply Nat.eq_of_mul_eq_mul_left pos
        calc
          _ = b * (H * T) := by ring
          _ = (4 * X) * a + b := by rw [← hT, fac]; ring
          _ = H * a + (p * a + b) := by rw [step]; ring
          _ = _ := by rw [hd]; ring
  · rintro ⟨δ, ε, c, e, f, u, L, M, t, pattern, hc, _, _, he, hu, hit, first, second⟩
    exact orderedOfQuadratics hp hr pattern hc he hu hit first second

/-- The universal assertion is equivalent to existence of simultaneous
quadratic data at every prime congruent to one modulo four. -/
theorem upstreamIffQuadratics :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
    (∀ p : ℕ, p.Prime → p % 4 = 1 → HasQuadratics p) := by
  rw [orderedTargetIffPrimeBranch]
  constructor
  · intro h p hp hr
    obtain ⟨x, y, z, dec⟩ := h p hp hr
    exact (orderedIffQuadratics hp hr).mp ((strictIffOrderedTarget hp.pos).mp
      (ErdosStraus.Order.strictOfPrimeDivisors hr hp.eq_one_or_self_of_dvd dec))
  · intro h p hp hr
    obtain ⟨x, y, z, _, _, dec⟩ := (strictIffOrderedTarget hp.pos).mpr
      ((orderedIffQuadratics hp hr).mpr (h p hp hr))
    exact ⟨x, y, z, dec⟩

end ErdosStraus.PellBridge
