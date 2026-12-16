import ShortNegativeFraction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

/-!
# Descent on the two factor tables of a nonresidue

Rows include denominators larger than the prime. Such a row can always
be replaced by a bounded row of strictly smaller defect. The theorem
at the end isolates the remaining supply of strict descents.
-/

namespace ErdosStraus.NonresidueDescent

open ErdosStraus.Upstream ErdosStraus.ShortNegativeFraction

variable {p q d B : ℕ}

/-- The two least positive representatives and the integer quotients. -/
structure Row (p q : ℕ) where
  s : ℕ
  i : ℕ
  b : ℕ
  L : ℕ
  A : ℕ
  neg : jacobiSym (q : ℤ) p = -1
  large : 2 ≤ q
  spos : 0 < s
  slt : s < q
  ipos : 0 < i
  ilt : i < q
  span : p + s = q * L
  dual : p * i + 1 = q * A
  det : s * i = q * b + 1

private theorem nonresidueLarge (hp : p.Prime) (neg : jacobiSym (q : ℤ) p = -1) :
    2 ≤ q := by
  by_contra! bad
  rcases (show q = 0 ∨ q = 1 by omega) with h | h
  · rw [h, Nat.cast_zero, jacobiSym.zero_left hp.one_lt] at neg
    contradiction
  · rw [h, Nat.cast_one, jacobiSym.one_left] at neg
    contradiction

private theorem coprimeOfSign (neg : jacobiSym (q : ℤ) p = -1) :
    p.Coprime q := by
  have unit : (q : ℤ).gcd p = 1 := by
    by_contra bad
    have hp : p ≠ 0 := by
      intro h
      rw [h, jacobiSym.zero_right] at neg
      contradiction
    have := jacobiSym.eq_zero_iff.mpr ⟨hp, bad⟩
    omega
  exact Nat.Coprime.symm (by simpa [Int.gcd] using unit : q.Coprime p)

/-- A row exists for every positive or oversized nonresidue. -/
theorem rowExists (hp : p.Prime) (neg : jacobiSym (q : ℤ) p = -1) :
    Nonempty (Row p q) := by
  have hq := nonresidueLarge hp neg
  have cp := coprimeOfSign neg
  have : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime p cp
  let x : ZMod q := -((u⁻¹ : (ZMod q)ˣ) : ZMod q)
  let i := x.val
  have hi : i < q := ZMod.val_lt x
  have hd : q ∣ p * i + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    unfold i
    rw [ZMod.natCast_zmod_val]
    unfold x
    rw [mul_neg, ← ZMod.coe_unitOfCoprime p cp]
    change -((u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) + 1 = 0
    rw [Units.mul_inv, neg_add_cancel]
  obtain ⟨A, hA⟩ := hd
  have ipos : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega, mul_zero, zero_add] at hA
    have : q ∣ 1 := ⟨A, hA⟩
    have := Nat.dvd_one.mp this
    omega
  have pm : 0 < p % q := by
    by_contra! h
    have dv : q ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have d1 : q ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left dv i)).mpr ⟨A, hA⟩
    have := Nat.dvd_one.mp d1
    omega
  let s := q - p % q
  let L := p / q + 1
  have lo := Nat.mod_lt p (show 0 < q by omega)
  have spos : 0 < s := by unfold s; omega
  have slt : s < q := by unfold s; omega
  have span : p + s = q * L := by
    unfold L s
    rw [mul_add, mul_one]
    have := Nat.mod_add_div p q
    omega
  have balance : s * i + q * A = q * (L * i) + 1 := by
    calc
      _ = (p + s) * i + 1 := by rw [← hA]; ring
      _ = _ := by rw [span]; ring
  have det : s * i = q * (L * i - A) + 1 := by
    have := Nat.mul_pos spos ipos
    rw [Nat.mul_sub]
    omega
  exact ⟨⟨s, i, _, L, A, neg, hq, spos, slt, ipos, hi, span, hA, det⟩⟩

namespace Row

variable (t : Row p q)

theorem belowS : t.b < t.s := by
  have lt := Nat.mul_lt_mul_of_pos_left t.ilt t.spos
  rw [t.det, mul_comm t.s q] at lt
  exact Nat.lt_of_mul_lt_mul_left (by omega : q * t.b < q * t.s)

theorem belowI : t.b < t.i := by
  have lt := Nat.mul_lt_mul_of_pos_right t.slt t.ipos
  rw [t.det] at lt
  exact Nat.lt_of_mul_lt_mul_left (by omega : q * t.b < q * t.i)

theorem balance : t.L * t.i = t.b + t.A := by
  apply Nat.eq_of_mul_eq_mul_left (by have := t.large; omega : 0 < q)
  have eq : q * (t.L * t.i) + 1 = q * (t.b + t.A) + 1 := by
    calc
      _ = t.s * t.i + (p * t.i + 1) := by rw [← mul_assoc, ← t.span]; ring
      _ = _ := by rw [t.det, t.dual]; ring
  omega

theorem coprimeS : t.s.Coprime q := by
  have d1 : t.s.gcd q ∣ 1 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right t.s q) t.b)).mpr
    rw [← t.det]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  exact Nat.dvd_one.mp d1

theorem coprimeI : t.i.Coprime q := by
  have d1 : t.i.gcd q ∣ 1 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right t.i q) t.b)).mpr
    rw [← t.det]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  exact Nat.dvd_one.mp d1

theorem remainder : q - p % q = t.s := by
  have span := t.span
  have := t.spos
  have := t.slt
  have lo : 0 < t.L := Nat.pos_of_mul_pos_left (by omega : 0 < q * t.L)
  have := Nat.mul_le_mul_left q (show 1 ≤ t.L from lo)
  have repr : p = (q - t.s) + q * (t.L - 1) := by
    rw [Nat.mul_sub, mul_one]
    omega
  have hmod := congrArg (· % q) repr
  change p % q = (q - t.s + q * (t.L - 1)) % q at hmod
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : q - t.s < q)] at hmod
  omega

/-- Defect zero or one is a short negative fraction. -/
theorem short (small : q < p) (done : t.b ≤ 1) : HasShort p := by
  refine ⟨q, t.large, small, t.neg, ?_⟩
  rw [t.remainder]
  rcases (show t.b = 0 ∨ t.b = 1 by omega) with h | h
  · have eq := t.det
    rw [h, mul_zero, zero_add] at eq
    have ds : t.s ∣ 1 := ⟨t.i, eq.symm⟩
    rw [Nat.dvd_one.mp ds]
    exact one_dvd _
  · exact ⟨t.i, by rw [t.det, h, mul_one]⟩

private theorem sameInverse {x y : ℕ} (cp : p.Coprime q)
    (hx : q ∣ p * x + 1) (hy : q ∣ p * y + 1) : x ≡ y [MOD q] := by
  apply Nat.ModEq.cancel_left_of_coprime cp.symm.gcd_eq_one
  exact Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)

/-- Multiplication by a divisor of L fixes s and computes b' as the
unique least residue satisfying d b' = b modulo s. -/
theorem moveL (v : Row p (q * d)) (hd : 0 < d) (hit : d ∣ t.L) :
    v.s = t.s ∧ d * v.b ≡ t.b [MOD t.s] ∧ v.b < t.s ∧ t.s.Coprime d := by
  obtain ⟨a, ha⟩ := hit
  have hs : v.s = t.s := by
    have left : q * d ∣ p + v.s := ⟨v.L, v.span⟩
    have right : q * d ∣ p + t.s := ⟨a, by rw [t.span, ha, mul_assoc]⟩
    have mod : v.s ≡ t.s [MOD q * d] := Nat.ModEq.add_left_cancel' p
      ((Nat.modEq_zero_iff_dvd.mpr left).trans (Nat.modEq_zero_iff_dvd.mpr right).symm)
    exact mod.eq_of_lt_of_lt v.slt (lt_of_lt_of_le t.slt (Nat.le_mul_of_pos_right q hd))
  have mod : d * v.b ≡ t.b [MOD t.s] := by
    apply Nat.ModEq.cancel_left_of_coprime t.coprimeS.gcd_eq_one
    apply Nat.ModEq.add_right_cancel' 1
    rw [← mul_assoc, ← v.det, ← t.det, hs]
    exact (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).symm
  exact ⟨hs, mod, hs ▸ v.belowS, (hs ▸ v.coprimeS : t.s.Coprime (q * d)).of_dvd_right
    (Nat.dvd_mul_left d q)⟩

/-- Multiplication by a divisor of A fixes i and computes the analogous
least residue modulo i. -/
theorem moveA (v : Row p (q * d)) (hd : 0 < d) (hit : d ∣ t.A) :
    v.i = t.i ∧ d * v.b ≡ t.b [MOD t.i] ∧ v.b < t.i ∧ t.i.Coprime d := by
  obtain ⟨a, ha⟩ := hit
  have hi : v.i = t.i := by
    have mod := sameInverse (coprimeOfSign v.neg) (x := v.i) (y := t.i) ⟨v.A, v.dual⟩
      ⟨a, by rw [t.dual, ha, mul_assoc]⟩
    exact mod.eq_of_lt_of_lt v.ilt (lt_of_lt_of_le t.ilt (Nat.le_mul_of_pos_right q hd))
  have mod : d * v.b ≡ t.b [MOD t.i] := by
    apply Nat.ModEq.cancel_left_of_coprime t.coprimeI.gcd_eq_one
    apply Nat.ModEq.add_right_cancel' 1
    rw [← mul_assoc, ← v.det, ← t.det, hi]
    exact (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)).symm
  exact ⟨hi, mod, hi ▸ v.belowI, (hi ▸ v.coprimeI : t.i.Coprime (q * d)).of_dvd_right
    (Nat.dvd_mul_left d q)⟩

private theorem jump {x y m : ℕ} (pos : 0 < x) (lt : x < m)
    (eq : x ≡ y [MOD m]) (ne : x ≠ y) : m < y := by
  change x % m = y % m at eq
  rw [Nat.mod_eq_of_lt lt] at eq
  by_contra! le
  rcases lt_or_eq_of_le le with small | same
  · rw [Nat.mod_eq_of_lt small] at eq
    contradiction
  · rw [same, Nat.mod_self] at eq
    omega

/-- A multiplier outside the tables changes both representatives. -/
theorem crossBounds {g k : ℕ} (v : Row p (q * d)) (hd : 0 < d)
    (outL : ¬ d ∣ t.L) (outA : ¬ d ∣ t.A)
    (gd : g ∣ d) (gl : g ∣ t.L) (kd : k ∣ d) (ka : k ∣ t.A) :
    q * g < v.s ∧ q * k < v.i := by
  have hq : 0 < q := by have := t.large; omega
  have hg := Nat.pos_of_dvd_of_pos gd hd
  have hk := Nat.pos_of_dvd_of_pos kd hd
  have span : q * g ∣ p + t.s := by rw [t.span]; exact mul_dvd_mul_left q gl
  have span' : q * g ∣ p + v.s := by
    rw [v.span]; exact dvd_mul_of_dvd_left (mul_dvd_mul_left q gd) _
  have dual : q * k ∣ p * t.i + 1 := by rw [t.dual]; exact mul_dvd_mul_left q ka
  have dual' : q * k ∣ p * v.i + 1 := by
    rw [v.dual]; exact dvd_mul_of_dvd_left (mul_dvd_mul_left q kd) _
  have sm : t.s ≡ v.s [MOD q * g] := Nat.ModEq.add_left_cancel' p
    ((Nat.modEq_zero_iff_dvd.mpr span).trans (Nat.modEq_zero_iff_dvd.mpr span').symm)
  have im := sameInverse ((coprimeOfSign v.neg).of_dvd_right (mul_dvd_mul_left q kd))
    (x := t.i) (y := v.i) dual dual'
  have sx : t.s ≠ v.s := by
    intro eq
    apply outL
    refine ⟨v.L, Nat.eq_of_mul_eq_mul_left hq ?_⟩
    rw [← t.span, eq, v.span, mul_assoc]
  have ix : t.i ≠ v.i := by
    intro eq
    apply outA
    refine ⟨v.A, Nat.eq_of_mul_eq_mul_left hq ?_⟩
    rw [← t.dual, eq, v.dual, mul_assoc]
  have hs := jump t.spos (t.slt.trans_le (Nat.le_mul_of_pos_right q hg)) sm sx
  have hi := jump t.ipos (t.ilt.trans_le (Nat.le_mul_of_pos_right q hk)) im ix
  exact ⟨hs, hi⟩

/-- Every factor shared with the original tables increases the cost.
The two common factors need not be coprime. -/
theorem crossCost {g k : ℕ} (v : Row p (q * d)) (hd : 0 < d)
    (outL : ¬ d ∣ t.L) (outA : ¬ d ∣ t.A)
    (gd : g ∣ d) (gl : g ∣ t.L) (kd : k ∣ d) (ka : k ∣ t.A) :
    q * g * k < d * v.b := by
  have hq : 0 < q := by have := t.large; omega
  have hg := Nat.pos_of_dvd_of_pos gd hd
  obtain ⟨hs, hi⟩ := t.crossBounds v hd outL outA gd gl kd ka
  have bound := Nat.mul_le_mul (show q * g + 1 ≤ v.s from hs) (show q * k + 1 ≤ v.i from hi)
  rw [v.det, add_mul, mul_add, mul_one, one_mul,
    show q * g * (q * k) = q * (q * g * k) by ring, mul_assoc q d] at bound
  have pos := Nat.mul_pos hq hg
  exact Nat.lt_of_mul_lt_mul_left (by omega : q * (q * g * k) < q * (d * v.b))

theorem signA : jacobiSym (t.A : ℤ) p = -1 := by
  have unit : jacobiSym (q : ℤ) p * jacobiSym (t.A : ℤ) p = 1 := by
    rw [← jacobiSym.mul_left, ← Nat.cast_mul, ← t.dual, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    apply Eq.trans _ (jacobiSym.one_left p)
    apply jacobiSym.mod_left'
    rw [show (p : ℤ) * (t.i : ℤ) + 1 = 1 + (t.i : ℤ) * (p : ℤ) by ring,
      Int.add_mul_emod_self_right]
  rw [t.neg, neg_one_mul] at unit
  omega

theorem smallA (hp : p.Prime) : t.A < p := by
  have le := Nat.mul_le_mul_left p (show t.i + 1 ≤ q from t.ilt)
  rw [mul_add, mul_one, mul_comm p q] at le
  have := hp.one_lt
  have := t.dual
  exact Nat.lt_of_mul_lt_mul_left (by omega : q * t.A < q * p)

/-- A bounded row and its inverse have the same i. Their defects are
multiplicative inverses modulo i. -/
theorem inverse (small : q < p) (v : Row p t.A) :
    v.i = t.i ∧ t.b * v.b ≡ 1 [MOD t.i] := by
  have lt : t.i < t.A := by
    have le := Nat.mul_le_mul_right t.i small.le
    have := t.dual
    exact Nat.lt_of_mul_lt_mul_left (by omega : q * t.i < q * t.A)
  have eq := sameInverse (coprimeOfSign v.neg) (x := v.i) (y := t.i)
    ⟨v.A, v.dual⟩ ⟨q, by rw [t.dual, mul_comm]⟩
  have hi := eq.eq_of_lt_of_lt v.ilt lt
  refine ⟨hi, Nat.ModEq.add_left_cancel' (t.A * v.b) ?_⟩
  rw [← add_mul, add_comm t.A, ← t.balance, ← v.det, hi, mul_assoc]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)).symm

/-- Removing a positive-sign divisor jointly reduces both coordinates.
The product inequality detects strict descent exactly. -/
theorem removeFactor {Q : ℕ} (hp : p.Prime) (eq : q = Q * d) (hd : 1 < d)
    (unit : jacobiSym (d : ℤ) p = 1) :
    ∃ v : Row p Q, v.s = t.s % Q ∧ v.i = t.i % Q ∧
      (v.b < t.b ↔ d * (t.s % Q) * (t.i % Q) ≤ t.s * t.i) := by
  have neg := t.neg
  rw [eq, Nat.cast_mul, jacobiSym.mul_left, unit, mul_one] at neg
  obtain ⟨v⟩ := rowExists hp neg
  have div : Q ∣ q := ⟨d, eq⟩
  have sm : v.s ≡ t.s [MOD Q] := Nat.ModEq.add_left_cancel' p
    ((Nat.modEq_zero_iff_dvd.mpr (show Q ∣ p + v.s from ⟨v.L, v.span⟩)).trans
      (Nat.modEq_zero_iff_dvd.mpr (by rw [t.span]; exact dvd_mul_of_dvd_left div _)).symm)
  have im := sameInverse (coprimeOfSign v.neg) (x := v.i) (y := t.i)
    ⟨v.A, v.dual⟩ (by rw [t.dual]; exact dvd_mul_of_dvd_left div _)
  change v.s % Q = t.s % Q at sm
  change v.i % Q = t.i % Q at im
  rw [Nat.mod_eq_of_lt v.slt] at sm
  rw [Nat.mod_eq_of_lt v.ilt] at im
  refine ⟨v, sm, im, ?_⟩
  rw [← sm, ← im, mul_assoc, v.det, t.det, mul_add, mul_one, ← mul_assoc,
    mul_comm d Q, ← eq]
  have dq : d ≤ q := eq ▸ Nat.le_mul_of_pos_left _ (by have := v.large; omega : 0 < Q)
  constructor
  · intro lt
    have le := Nat.mul_le_mul_left q (show v.b + 1 ≤ t.b from lt)
    rw [mul_add, mul_one] at le
    omega
  · intro le
    exact Nat.lt_of_mul_lt_mul_left (by omega : q * v.b < q * t.b)

/-- Overshooting p is harmless. The inverse row at A has strictly
smaller defect, even if the preceding input was arbitrarily large. -/
theorem overflow (hp : p.Prime) (big : p < q) :
    2 ≤ t.A ∧ t.A < p ∧ ∃ v : Row p t.A, v.i = t.b % t.A ∧ v.b < t.b := by
  have one : t.L = 1 := by
    have span := t.span
    have := t.slt
    have := t.spos
    by_contra bad
    by_cases low : t.L = 0
    · rw [low, mul_zero] at span
      omega
    have := Nat.mul_le_mul_left q (show 2 ≤ t.L by omega)
    omega
  have sum := t.balance
  rw [one, one_mul] at sum
  obtain ⟨v⟩ := rowExists hp t.signA
  have mod := sameInverse (coprimeOfSign t.signA) (x := v.i) (y := t.i)
    ⟨v.A, v.dual⟩ ⟨q, by rw [t.dual, mul_comm]⟩
  change v.i % t.A = t.i % t.A at mod
  rw [Nat.mod_eq_of_lt v.ilt, sum, Nat.add_mod_right] at mod
  exact ⟨v.large, t.smallA hp, v, mod, v.belowI.trans_le (mod ▸ Nat.mod_le _ _)⟩

end Row

/-- A positive-sign row where the defect q equals the entire common
factor of the two quotients. -/
structure Donor (p q d : ℕ) where
  s : ℕ
  i : ℕ
  L : ℕ
  A : ℕ
  unit : jacobiSym (d : ℤ) p = 1
  spos : 0 < s
  slt : s < d
  ipos : 0 < i
  ilt : i < d
  span : p + s = d * L
  dual : p * i + 1 = d * A
  det : s * i = d * q + 1
  common : L.gcd A = q

private theorem otherLarge {x y : ℕ} (lt : y < d) (eq : x * y = d * q + 1) : q < x := by
  by_contra! le
  have bound := Nat.mul_le_mul le lt.le
  rw [eq, mul_comm d q] at bound
  omega

/-- Crossing both tables to reach defect one is equivalent to starting
at a positive-sign row and absorbing its entire common factor. -/
theorem donor_iff (t : Row p q) (hd : 0 < d) :
    Nonempty (Donor p q d) ↔
      ∃ v : Row p (q * d), v.b = 1 ∧ ¬ d ∣ t.L ∧ ¬ d ∣ t.A := by
  constructor
  · rintro ⟨w⟩
    have neg : jacobiSym ((q * d : ℕ) : ℤ) p = -1 := by
      rw [Nat.cast_mul, jacobiSym.mul_left, t.neg, w.unit, mul_one]
    have dl := Nat.gcd_dvd_left w.L w.A
    have da := Nat.gcd_dvd_right w.L w.A
    rw [w.common] at dl da
    obtain ⟨l, hl⟩ := dl
    obtain ⟨a, ha⟩ := da
    have dle := Nat.le_mul_of_pos_left d (by have := t.large; omega : 0 < q)
    let v : Row p (q * d) :=
      ⟨w.s, w.i, 1, l, a, neg, t.large.trans (Nat.le_mul_of_pos_right q hd),
        w.spos, w.slt.trans_le dle, w.ipos, w.ilt.trans_le dle,
        by rw [w.span, hl, ← mul_assoc, mul_comm d q],
        by rw [w.dual, ha, ← mul_assoc, mul_comm d q],
        by rw [w.det, mul_one, mul_comm d q]⟩
    refine ⟨v, rfl, ?_, ?_⟩
    · intro hit
      have low : v.s < q := (t.moveL v hd hit).1.symm ▸ t.slt
      exact (otherLarge w.ilt w.det).not_ge low.le
    · intro hit
      have low : v.i < q := (t.moveA v hd hit).1.symm ▸ t.ilt
      exact (otherLarge w.slt (by rw [mul_comm w.i, w.det] : w.i * w.s = d * q + 1)).not_ge low.le
  · rintro ⟨v, done, outL, outA⟩
    have sign := v.neg
    rw [Nat.cast_mul, jacobiSym.mul_left, t.neg, neg_one_mul] at sign
    have det := v.det
    rw [done, mul_one] at det
    have big : 1 < d := by
      by_contra! le
      exact outL (by rw [show d = 1 by omega]; exact one_dvd _)
    obtain ⟨hs, hi⟩ := t.crossBounds v hd outL outA
      (one_dvd _) (one_dvd _) (one_dvd _) (one_dvd _)
    rw [mul_one] at hs hi
    have cop : v.L.gcd v.A = 1 := by
      have balance := v.balance
      rw [done] at balance
      apply Nat.dvd_one.mp
      apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_right v.L v.A)).mpr
      rw [← balance]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    refine ⟨⟨v.s, v.i, q * v.L, q * v.A, by omega, v.spos, ?_, v.ipos, ?_,
      by rw [v.span, ← mul_assoc, mul_comm d q],
      by rw [v.dual, ← mul_assoc, mul_comm d q],
      by rw [det, mul_comm d q], by rw [Nat.gcd_mul_left, cop, mul_one]⟩⟩
    · by_contra! le
      have bound := Nat.mul_le_mul le (show q + 1 ≤ v.i from hi)
      rw [det, mul_add, mul_one, mul_comm d q] at bound
      omega
    · by_contra! le
      have bound := Nat.mul_le_mul (show q + 1 ≤ v.s from hs) le
      rw [det, add_mul, one_mul] at bound
      omega

/-- A bounded nonresidue with defect below the indicated threshold. -/
def Lower (p B : ℕ) : Prop :=
  ∃ q : ℕ, q < p ∧ ∃ v : Row p q, v.b < B

/-- A negative row can always be reduced into the prescribed interval. -/
theorem lowerOfRow (hp : p.Prime) (v : Row p q) (below : v.b < B) : Lower p B := by
  rcases lt_trichotomy q p with small | same | big
  · exact ⟨q, small, v, below⟩
  · have cop := coprimeOfSign v.neg
    rw [same] at cop
    have := cop.gcd_eq_one
    rw [Nat.gcd_self] at this
    exact (hp.ne_one this).elim
  · obtain ⟨_, small, w, _, lt⟩ := v.overflow hp big
    exact ⟨v.A, small, w, lt.trans below⟩

/-- A positive-sign divisor can be removed whenever the modular product
falls by at least that factor. -/
theorem lowerOfRemoval {Q : ℕ} (hp : p.Prime) (t : Row p q) (eq : q = Q * d)
    (hd : 1 < d) (unit : jacobiSym (d : ℤ) p = 1)
    (hit : d * (t.s % Q) * (t.i % Q) ≤ t.s * t.i) : Lower p t.b := by
  obtain ⟨v, _, _, iff⟩ := t.removeFactor hp eq hd unit
  exact lowerOfRow hp v (iff.mpr hit)

/-- A donor gives a short negative fraction even if the resulting
denominator overshoots the prime. -/
theorem shortOfDonor (hp : p.Prime) (t : Row p q) (w : Donor p q d) : HasShort p := by
  obtain ⟨v, done, _, _⟩ := (donor_iff t (w.spos.trans w.slt)).mp ⟨w⟩
  obtain ⟨_, lt, r, below⟩ := lowerOfRow hp v (by omega : v.b < 2)
  exact r.short lt (by omega)

private theorem primeFactor (hp : p.Prime) {Q : ℕ} (neg : jacobiSym (Q : ℤ) p = -1) :
    ∃ q : ℕ, q.Prime ∧ jacobiSym (q : ℤ) p = -1 ∧ q ∣ Q := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    have two := nonresidueLarge hp neg
    have prime := Nat.minFac_prime (show Q ≠ 1 by omega)
    have dv := Nat.minFac_dvd Q
    have prod := congrArg (fun n : ℕ => jacobiSym (n : ℤ) p) (Nat.mul_div_cancel' dv)
    change jacobiSym (↑(Q.minFac * (Q / Q.minFac)) : ℤ) p = jacobiSym (Q : ℤ) p at prod
    rw [Nat.cast_mul, jacobiSym.mul_left, neg] at prod
    rcases jacobiSym.trichotomy (Q.minFac : ℤ) p with zero | unit | minus
    · rw [zero, zero_mul] at prod
      contradiction
    · rw [unit, one_mul] at prod
      obtain ⟨q, hq, hsign, div⟩ := ih _ (Nat.div_lt_self (by omega) prime.one_lt) prod
      refine ⟨q, hq, hsign, div.trans ?_⟩
      exact ⟨Q.minFac, by rw [mul_comm, Nat.mul_div_cancel' dv]⟩
    · exact ⟨Q.minFac, prime, minus, dv⟩

/-- A direct hit in a prime base row. -/
def Table (t : Row p q) (d : ℕ) : Prop :=
  (d ∣ t.L ∧ d ≡ t.b [MOD t.s]) ∨ (d ∣ t.A ∧ d ≡ t.b [MOD t.i])

private theorem tableTest {m : ℕ} (v : Row p (q * d))
    (b : ℕ) (mod : d * v.b ≡ b [MOD m]) (lt : v.b < m) (cp : m.Coprime d)
    (zero : v.b = 0 → m = 1) : (d ≡ b [MOD m] ↔ v.b ≤ 1) := by
  constructor
  · intro eq
    by_contra! big
    have e : v.b ≡ 1 [MOD m] := by
      apply Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one
      rw [mul_one]
      exact mod.trans eq.symm
    exact big.ne' (e.eq_of_lt_of_lt lt (big.trans lt))
  · intro low
    rcases (show v.b = 0 ∨ v.b = 1 by omega) with h | h
    · simp [Nat.ModEq, zero h, Nat.mod_one]
    · rwa [h, mul_one] at mod

/-- It suffices to check rows based at nonresidue primes and donors
of nonresidue prime defect. Every short hit falls into one of these
two classes, with the original denominator qd unchanged. -/
theorem shortIffPrime (hp : p.Prime) :
    HasShort p ↔ ∃ q d : ℕ, q.Prime ∧ 0 < d ∧ q * d < p ∧ ∃ t : Row p q,
      (jacobiSym (d : ℤ) p = 1 ∧ Table t d) ∨ Nonempty (Donor p q d) := by
  constructor
  · rintro ⟨Q, large, small, neg, hit⟩
    obtain ⟨q, prime, minus, d, eq⟩ := primeFactor hp neg
    subst Q
    have hd := Nat.pos_of_mul_pos_left (by omega : 0 < q * d)
    obtain ⟨t⟩ := rowExists hp minus
    obtain ⟨v⟩ := rowExists hp neg
    rw [v.remainder] at hit
    have low : v.b ≤ 1 := by
      by_contra! big
      have eq : v.b ≡ 1 [MOD v.s] := by
        apply Nat.ModEq.cancel_left_of_coprime v.coprimeS.gcd_eq_one
        apply Nat.ModEq.add_right_cancel' 1
        rw [mul_one, ← v.det]
        exact (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).trans
          (Nat.modEq_zero_iff_dvd.mpr hit).symm
      exact big.ne' (eq.eq_of_lt_of_lt v.belowS (big.trans v.belowS))
    have unit := neg
    rw [Nat.cast_mul, jacobiSym.mul_left, minus, neg_one_mul] at unit
    refine ⟨q, d, prime, hd, small, t, ?_⟩
    by_cases dl : d ∣ t.L
    · obtain ⟨s, mod, lt, cp⟩ := t.moveL v hd dl
      refine Or.inl ⟨by omega, Or.inl ⟨dl, (tableTest v t.b mod lt cp ?_).mpr low⟩⟩
      intro h
      have det := v.det
      rw [h, mul_zero, zero_add, s] at det
      exact Nat.dvd_one.mp ⟨v.i, det.symm⟩
    by_cases da : d ∣ t.A
    · obtain ⟨i, mod, lt, cp⟩ := t.moveA v hd da
      refine Or.inl ⟨by omega, Or.inr ⟨da, (tableTest v t.b mod lt cp ?_).mpr low⟩⟩
      intro h
      have det := v.det
      rw [h, mul_zero, zero_add, i, mul_comm] at det
      exact Nat.dvd_one.mp ⟨v.s, det.symm⟩
    have cost := t.crossCost v hd dl da (one_dvd _) (one_dvd _) (one_dvd _) (one_dvd _)
    have pos := Nat.pos_of_mul_pos_left (show 0 < d * v.b by omega)
    exact Or.inr ((donor_iff t hd).mpr ⟨v, by omega, dl, da⟩)
  · rintro ⟨q, d, _, hd, small, t, ⟨unit, direct⟩ | ⟨w⟩⟩
    · have neg : jacobiSym ((q * d : ℕ) : ℤ) p = -1 := by
        rw [Nat.cast_mul, jacobiSym.mul_left, t.neg, unit, mul_one]
      obtain ⟨v⟩ := rowExists hp neg
      apply v.short small
      rcases direct with ⟨dl, eq⟩ | ⟨da, eq⟩
      · obtain ⟨s, mod, lt, cp⟩ := t.moveL v hd dl
        apply (tableTest v t.b mod lt cp ?_).mp eq
        intro h
        have det := v.det
        rw [h, mul_zero, zero_add, s] at det
        exact Nat.dvd_one.mp ⟨v.i, det.symm⟩
      · obtain ⟨i, mod, lt, cp⟩ := t.moveA v hd da
        apply (tableTest v t.b mod lt cp ?_).mp eq
        intro h
        have det := v.det
        rw [h, mul_zero, zero_add, i, mul_comm] at det
        exact Nat.dvd_one.mp ⟨v.s, det.symm⟩
    · obtain ⟨donor⟩ := w
      exact shortOfDonor hp t donor

/-- A descending residue in either table is sufficient even if qd is
larger than p. The row is constructed, rather than assumed to exist. -/
theorem lowerOfTable (hp : p.Prime) (t : Row p q) (hd : 0 < d)
    (unit : jacobiSym (d : ℤ) p = 1) (below : B < t.b)
    (hit : (d ∣ t.L ∧ d * B ≡ t.b [MOD t.s]) ∨
           (d ∣ t.A ∧ d * B ≡ t.b [MOD t.i])) :
    Lower p t.b := by
  have neg : jacobiSym ((q * d : ℕ) : ℤ) p = -1 := by
    rw [Nat.cast_mul, jacobiSym.mul_left, t.neg, unit, mul_one]
  obtain ⟨v⟩ := rowExists hp neg
  apply lowerOfRow hp v
  suffices h : v.b = B by omega
  rcases hit with ⟨dv, eq⟩ | ⟨dv, eq⟩
  · obtain ⟨_, mod, lt, cop⟩ := t.moveL v hd dv
    have e := Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one (mod.trans eq.symm)
    exact e.eq_of_lt_of_lt lt (below.trans t.belowS)
  · obtain ⟨_, mod, lt, cop⟩ := t.moveA v hd dv
    have e := Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one (mod.trans eq.symm)
    exact e.eq_of_lt_of_lt lt (below.trans t.belowI)

/-- A positive common factor greater than one forces a strict descent.
If that factor has negative sign, it supplies the new denominator itself.
Otherwise it is used in the first factor table. -/
theorem lowerOfCommon (hp : p.Prime) (t : Row p q) (small : q < p)
    (pos : 0 < t.b) (common : 1 < t.b.gcd t.L) : Lower p t.b := by
  let d := t.b.gcd t.L
  have hd : 1 < d := common
  have dv : d ∣ t.b := Nat.gcd_dvd_left _ _
  have dle := Nat.le_of_dvd pos dv
  have ds : d < p := dle.trans_lt (t.belowS.trans (t.slt.trans small))
  rcases jacobiSym.trichotomy (d : ℤ) p with zero | unit | neg
  · have cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr fun h =>
      (Nat.le_of_dvd (by omega) h).not_gt ds
    exact ((jacobiSym.eq_zero_iff.mp zero).2
      (by simpa [Int.gcd] using cop.symm.gcd_eq_one)).elim
  · obtain ⟨B, eq⟩ := dv
    have bpos := Nat.pos_of_mul_pos_left (by omega : 0 < d * B)
    have lt : B < t.b := by
      have hlt := Nat.mul_lt_mul_of_pos_right hd bpos
      rw [one_mul, ← eq] at hlt
      exact hlt
    exact lowerOfTable hp t (by omega : 0 < d) unit lt
      (Or.inl ⟨Nat.gcd_dvd_right _ _, by rw [← eq]⟩)
  · obtain ⟨w⟩ := rowExists hp neg
    exact ⟨d, ds, w, w.belowS.trans_le (w.slt.le.trans dle)⟩

/-- A starting nonresidue exists independently of any descent hypothesis. -/
theorem start (hp : p.Prime) (hr : p % 4 = 1) :
    ∃ q : ℕ, q < p ∧ Nonempty (Row p q) := by
  let : Fact p.Prime := ⟨hp⟩
  have odd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare odd
  have neg : jacobiSym (a.val : ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using ha
  exact ⟨a.val, ZMod.val_lt a, rowExists hp neg⟩

/-- A minimal-defect row exists. The outstanding condition only needs
to address rows with a trivial gcd, since all others already descend. -/
theorem shortOfDescent (hp : p.Prime) (hr : p % 4 = 1)
    (supply : ∀ q < p, ∀ t : Row p q, 1 < t.b → t.b.Coprime t.L → Lower p t.b) :
    HasShort p := by
  classical
  have h : ∃ b : ℕ, ∃ q : ℕ, q < p ∧ ∃ t : Row p q, t.b = b := by
    obtain ⟨q, hq, ⟨t⟩⟩ := start hp hr
    exact ⟨t.b, q, hq, t, rfl⟩
  obtain ⟨q, small, t, minimal⟩ := Nat.find_spec h
  by_cases done : t.b ≤ 1
  · exact t.short small done
  have lower : Lower p t.b := by
    by_cases cop : t.b.Coprime t.L
    · exact supply q small t (by omega) cop
    · have pos := Nat.gcd_pos_of_pos_left t.L (by omega : 0 < t.b)
      change t.b.gcd t.L ≠ 1 at cop
      exact lowerOfCommon hp t small (by omega) (by omega)
  obtain ⟨r, lt, v, below⟩ := lower
  exact (Nat.find_min h (show v.b < Nat.find h by omega) ⟨r, lt, v, rfl⟩).elim

/-- The conditional reduction to the upstream ordered assertion. -/
theorem upstreamOfDescent
    (supply : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      ∀ q < p, ∀ t : Row p q, 1 < t.b → t.b.Coprime t.L → Lower p t.b) :
    ∀ n : ℕ, 2 < n → OrderedTarget n := by
  apply upstreamOfShort
  intro p hp hr
  exact shortOfDescent hp hr (supply p hp hr)

/-- Conditions left after the unconditional reductions. The third
condition puts b strictly below the least positive nonresidue. -/
structure Core (t : Row p q) : Prop where
  hard : 1 < t.b
  cop : t.b.Coprime t.L
  low : ∀ r : ℕ, jacobiSym (r : ℤ) p = -1 → t.b < r
  inv : ∀ v : Row p t.A, t.b ≤ v.b
  stable : ∀ Q d : ℕ, q = Q * d → 1 < d → jacobiSym (d : ℤ) p = 1 →
    t.s * t.i < d * (t.s % Q) * (t.i % Q)

/-- In particular, the missing descent only has to apply to core rows.
This statement does not postulate the existence of a starting row. -/
theorem shortOfCore (hp : p.Prime) (hr : p % 4 = 1)
    (supply : ∀ q < p, ∀ t : Row p q, Core t → Lower p t.b) :
    HasShort p := by
  apply shortOfDescent hp hr
  intro q small t hard cop
  by_contra stuck
  apply stuck
  apply supply q small t
  refine ⟨hard, cop, ?_, ?_, ?_⟩
  · intro r neg
    obtain ⟨v⟩ := rowExists hp neg
    by_contra! le
    exact stuck (lowerOfRow hp v (v.belowS.trans (v.slt.trans_le le)))
  · intro v
    exact le_of_not_gt (fun lt => stuck (lowerOfRow hp v lt))
  · intro Q d eq hd unit
    exact lt_of_not_ge (fun hit => stuck (lowerOfRemoval hp t eq hd unit hit))

theorem upstreamOfCore
    (supply : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      ∀ q < p, ∀ t : Row p q, Core t → Lower p t.b) :
    ∀ n : ℕ, 2 < n → OrderedTarget n := by
  apply upstreamOfShort
  intro p hp hr
  exact shortOfCore hp hr (supply p hp hr)

end ErdosStraus.NonresidueDescent
