import DualTable
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.SetTheory.Cardinal.Finite

/-! # Combining actual ratios across two factors

Each occurrence of a prime can occur in the numerator, in the denominator,
or in neither. The two factors may share primes. Their product pays for
all occurrences, including those used on both sides.
-/

namespace ErdosStraus.RatioGluing

open ErdosStraus.SignedRatios ErdosStraus.DualTable ErdosStraus.Universal

variable {t A B C X N : ℕ}

/-- The unfiltered ratio predicate from SignedRatios, with no exponent test. -/
def Actual (X : ℕ) (z : (ZMod t)ˣ) : Prop :=
  ∃ u v : ℕ, u*v ∣ X ∧ (z : ZMod t)*v = u

/-- The prescribed factor A is assigned to the numerator. The rest of X
can be used in either direction or left unused. -/
def Adaptive (t A X : ℕ) : Prop :=
  ∃ u v : ℕ, u*v ∣ X ∧ t ∣ A*u+v

/-- The target after assigning A to one side. -/
noncomputable def target (unit : t.Coprime A) : (ZMod t)ˣ :=
  -(ZMod.unitOfCoprime A unit.symm)⁻¹

/-- Multiplication by a unit makes the ratio test exact for composite t. -/
theorem adaptiveIffActual (unit : t.Coprime A) :
    Adaptive t A X ↔ Actual X (target unit) := by
  have cancel : (A : ZMod t)*(target unit : ZMod t) = -1 := by
    rw [← ZMod.coe_unitOfCoprime A unit.symm]
    simp [target]
  unfold Adaptive Actual
  refine exists_congr fun u => exists_congr fun v => and_congr_right fun _ => ?_
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
  symm
  rw [← Units.mul_right_inj (ZMod.unitOfCoprime A unit.symm), ZMod.coe_unitOfCoprime,
    ← mul_assoc, cancel, neg_one_mul, neg_eq_iff_add_eq_zero, add_comm]

/-- Multiplying the two witnesses respects all prime multiplicities. -/
theorem actualMul {b c : (ZMod t)ˣ} (left : Actual B b) (right : Actual C c) :
    Actual (B*C) (b*c) := by
  obtain ⟨u, v, budget, ub⟩ := left
  obtain ⟨w, z, stock, wc⟩ := right
  refine ⟨u*w, v*z, ?_, ?_⟩
  · rw [show u*w*(v*z) = u*v*(w*z) by ring]
    exact mul_dvd_mul budget stock
  · rw [Units.val_mul, Nat.cast_mul, Nat.cast_mul, ← ub, ← wc]
    ring

private theorem unitRatio {u v : ℕ} (unit : t.Coprime (u*v)) :
    ∃ z : (ZMod t)ˣ, (z : ZMod t)*v = u := by
  obtain ⟨hu, hv⟩ := Nat.coprime_mul_iff_right.mp unit
  let a := ZMod.unitOfCoprime u hu.symm
  let b := ZMod.unitOfCoprime v hv.symm
  refine ⟨a/b, ?_⟩
  simpa only [Units.val_mul, a, b, ZMod.coe_unitOfCoprime] using
    congrArg Units.val (div_mul_cancel a b)

/-- Every ratio on the product splits across B and C, even if they
share a prime. No relaxation of the occurrence counts is needed. -/
theorem actualProductIff (positive : 0 < B*C) (unit : t.Coprime (B*C))
    (z : (ZMod t)ˣ) :
    Actual (B*C) z ↔ ∃ b c : (ZMod t)ˣ, Actual B b ∧ Actual C c ∧ b*c = z := by
  constructor
  · rintro ⟨u, v, budget, eqn⟩
    obtain ⟨m, n, left, right, total⟩ := exists_dvd_and_dvd_of_dvd_mul budget
    obtain ⟨i, j, im, jn, numer⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (show u ∣ m*n from ⟨v, total.symm⟩)
    obtain ⟨k, mk⟩ := im
    obtain ⟨l, nl⟩ := jn
    have hu := Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos budget positive)
    have denom : v = k*l := by
      apply Nat.eq_of_mul_eq_mul_left hu
      rw [total, mk, nl, numer]
      ring
    rw [mk] at left
    rw [nl] at right
    obtain ⟨b, hb⟩ := unitRatio (unit.of_dvd_right (left.trans (Nat.dvd_mul_right B C)))
    obtain ⟨c, hc⟩ := unitRatio (unit.of_dvd_right (right.trans (Nat.dvd_mul_left C B)))
    refine ⟨b, c, ⟨i, k, left, hb⟩, ⟨j, l, right, hc⟩, ?_⟩
    have hv := unit.of_dvd_right ((Nat.dvd_mul_left v u).trans budget)
    apply Units.ext
    apply (ZMod.unitOfCoprime v hv.symm).mul_left_inj.mp
    rw [ZMod.coe_unitOfCoprime, eqn, numer, denom, Units.val_mul, Nat.cast_mul,
      Nat.cast_mul, ← hb, ← hc]
    ring
  · rintro ⟨b, c, left, right, rfl⟩
    exact actualMul left right

/-- A successful assignment on a subfactor gives a full pair witness. -/
theorem hitOfAdaptive (budget : A*X ∣ N) (hit : Adaptive t A X) : Hit t N := by
  obtain ⟨u, v, stock, sum⟩ := hit
  exact ⟨A*u, v, by rw [Nat.mul_assoc]; exact (Nat.mul_dvd_mul_left A stock).trans budget, sum⟩

variable {Q : Type*} [Group Q]

/-- It suffices for B to realize a whole fiber of any group homomorphism
and for C to reach the complementary fiber. Taking anchor = 1 makes the
first fiber the kernel. -/
theorem adaptiveOfFiber (unit : t.Coprime A) (π : (ZMod t)ˣ →* Q)
    (anchor c : (ZMod t)ˣ)
    (cover : ∀ b : (ZMod t)ˣ, π b = π anchor → Actual B b)
    (right : Actual C c) (matchFiber : π anchor * π c = π (target unit)) :
    Adaptive t A (B*C) := by
  have left := cover (target unit / c) (by rw [map_div, ← matchFiber, mul_div_cancel_right])
  apply (adaptiveIffActual unit).mpr
  simpa only [div_mul_cancel] using actualMul left right

/-- The quotient criterion with a fully covered kernel. -/
theorem hitOfKernel (unit : t.Coprime A) (budget : A*(B*C) ∣ N)
    (π : (ZMod t)ˣ →* Q) (cover : ∀ b ∈ π.ker, Actual B b)
    {c : (ZMod t)ˣ} (right : Actual C c) (matchFiber : π c = π (target unit)) :
    Hit t N := by
  apply hitOfAdaptive budget
  exact adaptiveOfFiber unit π 1 c (fun b hb => cover b (by
    change π b = 1
    rwa [map_one] at hb)) right (by rwa [map_one, one_mul])

/-- When the actual ratios of B are exactly the kernel, projection to
the quotient loses no solutions on the original integer. -/
theorem adaptiveIffQuotient (unit : t.Coprime A) (positive : 0 < B*C)
    (cop : t.Coprime (B*C)) (π : (ZMod t)ˣ →* Q)
    (full : ∀ b : (ZMod t)ˣ, Actual B b ↔ π b = 1) :
    Adaptive t A (B*C) ↔ ∃ c : (ZMod t)ˣ, Actual C c ∧ π c = π (target unit) := by
  constructor
  · intro hit
    obtain ⟨b, c, left, right, eqn⟩ :=
      (actualProductIff positive cop _).mp ((adaptiveIffActual unit).mp hit)
    exact ⟨c, right, by rw [← eqn, map_mul, (full b).mp left, one_mul]⟩
  · rintro ⟨c, right, matchFiber⟩
    exact adaptiveOfFiber unit π 1 c (fun b hb => (full b).mpr (by rwa [map_one] at hb))
      right (by rwa [map_one, one_mul])

/-- A pair of partial fibers suffices when the counts of distinct ratios
add to more than the size of the kernel. -/
theorem productOfFiberCounts {G : Type*} [Group G] [Finite G] (π : G →* Q)
    (anchor goal : G) (L R : Finset G)
    (left : ∀ b ∈ L, π b = π anchor)
    (right : ∀ c ∈ R, π anchor * π c = π goal)
    (large : Nat.card π.ker < L.card + R.card) :
    ∃ b ∈ L, ∃ c ∈ R, b*c = goal := by
  classical
  let f : G → G := fun c => goal / c
  have inj : Function.Injective f := by
    intro x y e
    simpa only [f, div_eq_mul_inv, mul_right_inj, inv_inj] using e
  let S := L ∪ R.image f
  have fiber : ∀ z ∈ S, π z = π anchor := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact left z h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
    dsimp [f]
    rw [map_div, ← right c hc, mul_div_cancel_right]
  let into : ↥S → π.ker := fun z => ⟨anchor⁻¹*z.val, by
    change π (anchor⁻¹*z.val) = 1
    rw [map_mul, map_inv, fiber _ z.property, inv_mul_cancel]⟩
  have emb : Function.Injective into := by
    intro a b e
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  have bound : S.card ≤ Nat.card π.ker := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
      Nat.card_le_card_of_injective into emb
  have size := Finset.card_union_add_card_inter L (R.image f)
  rw [Finset.card_image_of_injective R inj] at size
  change S.card + (L ∩ R.image f).card = _ at size
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (L ∩ R.image f).card by omega)
  obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hb
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨_, hl, c, hc, div_mul_cancel _ _⟩

/-- Partial coverage on both sides gives an actual hit. The integer
budgets are independent even when their prime supports overlap. -/
theorem adaptiveOfFiberCounts [NeZero t] (unit : t.Coprime A)
    (π : (ZMod t)ˣ →* Q) (anchor : (ZMod t)ˣ) (L R : Finset (ZMod t)ˣ)
    (left : ∀ b ∈ L, Actual B b ∧ π b = π anchor)
    (right : ∀ c ∈ R, Actual C c ∧ π anchor * π c = π (target unit))
    (large : Nat.card π.ker < L.card + R.card) :
    Adaptive t A (B*C) := by
  obtain ⟨b, hb, c, hc, eqn⟩ := productOfFiberCounts π anchor (target unit) L R
    (fun z hz => (left z hz).2) (fun z hz => (right z hz).2) large
  apply (adaptiveIffActual unit).mpr
  rw [← eqn]
  exact actualMul (left b hb).1 (right c hc).1

/-- Either lifting theorem now gives three denominators on the specified
table. The integer used to obtain a hit can be a proper divisor of N. -/
theorem completionOfAdaptive {p d : ℕ} (hp : 0 < p) (hN : 0 < N)
    (unit : t.Coprime d) (table : 4*N = d^2+p*t) (integral : d^2 ∣ p*N)
    (budget : A*X ∣ N) (hit : Adaptive t A X) :
    ∃ y z, Decomposition p (p*N/d^2) y z :=
  (rootIffCompletion hp hN unit table integral).mp
    ((hitIffRoot hN unit table).mp (hitOfAdaptive budget hit))

end ErdosStraus.RatioGluing
