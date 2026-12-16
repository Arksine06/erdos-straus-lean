import PellBridge

/-!
# A common transfer for two adjacent continuants

For a tail with numerator T and denominator z, prepending m gives the
numerator Y = mT - z. The criterion uses the pair T,z directly. It does
not depend on the number of entries in a continued fraction expansion.
The four-entry case has T = Xz - 1. A final edge weight q replaces 1.
-/

namespace ErdosStraus.ContinuantTransfer

open ErdosStraus.Universal ErdosStraus.Upstream ErdosStraus.PellBridge

variable {p δ ε c Y m T z q X : ℕ}

/-- The last denominator is integral exactly under this divisibility. -/
theorem tailTest (row : m * T = Y + z) :
    z ∣ ε * c * m * Y ↔ z ∣ ε * c * m ^ 2 * T := by
  have eq : ε * c * m ^ 2 * T = ε * c * m * Y + ε * c * m * z := by
    calc
      _ = ε * c * m * (m * T) := by ring
      _ = _ := by rw [row]; ring
  rw [eq, Nat.dvd_add_iff_left (Nat.dvd_mul_left z _)]

/-- Explicit denominator recovery. Only the product of the two pattern
coefficients has to be the input. The tail need not be reduced. -/
theorem denominatorsOfTail (hprod : p = δ * ε) (hδ : 0 < δ) (hε : 0 < ε)
    (hc : 0 < c) (hy : 0 < Y) (hm : 0 < m)
    (box : 4 * c * Y = δ * T + ε) (row : m * T = Y + z)
    (last : ε * c * m * Y = z * q) :
    Decomposition p (δ * c * Y) (ε * c * m) q := by
  have pos : 0 < z * q := by rw [← last]; positivity
  refine ⟨by positivity, by positivity, Nat.pos_of_mul_pos_left pos, ?_⟩
  calc
    _ = p * c * q * (m * (4 * c * Y)) := by rw [hprod]; ring
    _ = p * c * q * (δ * (Y + z) + ε * m) := by rw [box, ← row]; ring
    _ = p * (δ * c * (z * q) + δ * c * Y * q + ε * c * m * q) := by ring
    _ = _ := by rw [← last]; ring

/-- For a last pair T = Xz - q, divisibility may be checked on q
without using X. In particular, a unit edge only needs z dividing
the product of the coefficient, the scale and the square of m. -/
theorem edgeTest (lastPair : X * z = T + q) :
    z ∣ ε * c * m ^ 2 * T ↔ z ∣ ε * c * m ^ 2 * q := by
  have both : z ∣ ε * c * m ^ 2 * T + ε * c * m ^ 2 * q := by
    rw [← Nat.mul_add, ← lastPair]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_left z X) _
  constructor
  · intro h
    exact (Nat.dvd_add_iff_right h).mpr both
  · intro h
    exact (Nat.dvd_add_iff_left h).mpr both

/-- Transfer for a four-entry determinant, with arbitrary final weight. -/
theorem ofWeightedTail (hprod : p = δ * ε) (hδ : 0 < δ) (hε : 0 < ε)
    (hc : 0 < c) (hy : 0 < Y) (hm : 0 < m)
    (box : 4 * c * Y = δ * T + ε) (row : m * T = Y + z)
    (lastPair : X * z = T + q) (hit : z ∣ ε * c * m ^ 2 * q) :
    ∃ x y w, Decomposition p x y w := by
  obtain ⟨w, last⟩ := (tailTest row).mpr ((edgeTest lastPair).mpr hit)
  exact ⟨_, _, w, denominatorsOfTail hprod hδ hε hc hy hm box row last⟩

/-- The unbounded tail condition is stated without an explicit expansion
or an extra coprimality assumption. -/
def HasTail (p : ℕ) : Prop :=
  ∃ δ ε c Y m T z : ℕ, ((δ = p ∧ ε = 1) ∨ (δ = 1 ∧ ε = p)) ∧
    0 < c ∧ 0 < Y ∧ 0 < m ∧ 0 < z ∧ 4 * c * Y = δ * T + ε ∧
    m * T = Y + z ∧ z ∣ ε * c * m ^ 2 * T

/-- On the prime branch every ordered solution supplies a tail.
In this direction z may even be taken to divide c. -/
theorem orderedIffTail (hp : p.Prime) (hr : p % 4 = 1) :
    OrderedTarget p ↔ HasTail p := by
  constructor
  · intro ordered
    obtain ⟨δ, ε, c, e, f, u, L, M, t, pat, hc, _, _, he, hu, hit, first, second⟩ :=
      (orderedIffQuadratics hp hr).mp ordered
    have hc4 : ¬ 4 ∣ c := fun h =>
      (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hc 2 (show 2 * 2 ∣ c from h)))
    have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => hc4 (h ▸ dvd_zero _)
    obtain ⟨a, b, d, ha, hb, hd, _, _, sum, box⟩ :=
      recover (by omega : δ % 4 = 1) (by omega : ε % 4 = 1) hc4 he hu hit first second
    refine ⟨δ, ε, c * a, d, b, e * u ^ 2, a, pat, by positivity, hd, hb, ha,
      ?_, ?_, ?_⟩
    · rw [← box]; ring
    · rw [sum, add_comm]
    · exact ⟨ε * c * b ^ 2 * (e * u ^ 2), by ring⟩
  · rintro ⟨δ, ε, c, Y, m, T, z, pat, hc, hy, hm, _, box, row, hit⟩
    have hprod : p = δ * ε := by
      rcases pat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    obtain ⟨w, last⟩ := (tailTest row).mpr hit
    have dec := denominatorsOfTail hprod (by omega) (by omega) hc hy hm box row last
    exact (strictIffOrderedTarget hp.pos).mp
      (ErdosStraus.Order.strictOfPrimeDivisors hr hp.eq_one_or_self_of_dvd dec)

/-- Existence of the needed tail at every prime remains open. -/
theorem upstreamIffTail :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
    (∀ p : ℕ, p.Prime → p % 4 = 1 → HasTail p) := by
  rw [upstreamIffQuadratics]
  constructor
  · intro h p hp hr
    exact (orderedIffTail hp hr).mp ((orderedIffQuadratics hp hr).mpr (h p hp hr))
  · intro h p hp hr
    exact (orderedIffQuadratics hp hr).mp ((orderedIffTail hp hr).mpr (h p hp hr))

/-- The power of two may be shared between the first coefficient and
the remainder. In particular, X itself need not be divisible by four.
This uses only the two displayed integer rows, at any expansion length. -/
theorem sharedFactorFour {r s : ℕ} (hprod : p = δ * ε) (hδ : 0 < δ) (hε : 0 < ε)
    (hq : 0 < q) (hs : 0 < s) (first : X * q = δ * r + ε)
    (second : m * r = q + s) (even : 4 ∣ X * s) (support : 4 * s ∣ X * m ^ 2) :
    ∃ a b w : ℕ, 4 * a = X * q ∧ 4 * b = X * m ∧ s * w = b * q ∧
      Decomposition p (δ * a) (ε * b) (ε * w) := by
  obtain ⟨u, hu⟩ := even
  obtain ⟨v, hv⟩ := support
  have hxm : 4 ∣ X * m := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    refine ⟨u * v, ?_⟩
    calc
      _ = X * (X * m ^ 2) := by ring
      _ = 4 * (X * s) * v := by rw [hv]; ring
      _ = _ := by rw [hu]; ring
  obtain ⟨b, hb⟩ := hxm
  have aux : X * q + 4 * u = 4 * (b * r) := by
    rw [← hu, ← Nat.mul_add, ← second, ← Nat.mul_assoc X m, hb]
    ring
  have hxq : 4 ∣ X * q := by omega
  obtain ⟨a, ha⟩ := hxq
  have hw : s ∣ b * q := by
    have aux2 : b * q + b * s = s * (v * r) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      calc
        _ = 4 * b * (q + s) := by ring
        _ = X * m ^ 2 * r := by rw [← hb, ← second]; ring
        _ = _ := by rw [hv]; ring
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left s b)).mpr ⟨v * r, aux2⟩
  obtain ⟨w, hw⟩ := hw
  have ax : 0 < X * q := by omega
  have hX := Nat.pos_of_mul_pos_right ax
  have hm : 0 < m := Nat.pos_of_mul_pos_right (by omega : 0 < m * r)
  have pa : 0 < a := by omega
  have pb : 0 < b := Nat.pos_of_mul_pos_left (by rw [← hb]; positivity : 0 < 4 * b)
  have pw : 0 < w := Nat.pos_of_mul_pos_left (by rw [← hw]; positivity : 0 < s * w)
  have row : r * b * w = a * (b + w) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      _ = X * (m * r) * w := by
        rw [← Nat.mul_assoc X m, hb]
        ring
      _ = X * q * w + X * (s * w) := by rw [second]; ring
      _ = X * q * w + X * q * b := by rw [← hw]; ring
      _ = _ := by rw [ha]; ring
  refine ⟨a, b, w, ha.symm, hb.symm, hw.symm, by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = p * ε * (4 * a) * b * w := by rw [hprod]; ring
    _ = p * ε * (δ * (r * b * w) + ε * b * w) := by rw [← ha, first]; ring
    _ = _ := by rw [row]; ring

end ErdosStraus.ContinuantTransfer
