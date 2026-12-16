import DualTable

/-! # Recovering a factorization from least positive residues

The two orientations of the smaller factor give two quadratic congruences.
The coefficient r is assigned to one side of a product before testing it.
-/

namespace ErdosStraus.SmallRepresentatives

open ErdosStraus.DualTable ErdosStraus.Universal

/-- The weight r is fixed in advance. -/
def WeightedHit (t r V : ℕ) : Prop :=
  ∃ u v : ℕ, u*v = V ∧ t ∣ r*u+v

/-- The representatives are residues of the factors. Only one of them
has to divide V as an integer. -/
def SmallPair (t r V : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < t ∧ 0 < b ∧ b < t ∧ t ∣ r*a+b ∧
    a*b ≡ V [MOD t] ∧ ((a^2 ≤ V ∧ a ∣ V) ∨ (b^2 ≤ V ∧ b ∣ V))

private theorem nonzeroMod {x t V : ℕ} (ht : 2 ≤ t) (unit : t.Coprime V)
    (factor : x ∣ V) : 0 < x % t := by
  by_contra! h
  have divides : t ∣ V := (Nat.dvd_of_mod_eq_zero (by omega : x % t = 0)).trans factor
  have one : t ∣ 1 := (show t ∣ Nat.gcd t V from Nat.dvd_gcd (dvd_refl t) divides)
    |>.trans (by rw [unit.gcd_eq_one])
  have := Nat.le_of_dvd (by decide : 0 < 1) one
  omega

private theorem smallerSquare {a b V : ℕ} (order : a ≤ b) (product : a*b = V) :
    a^2 ≤ V := by rw [pow_two, ← product]; exact Nat.mul_le_mul_left a order

private theorem belowModulus {a t V : ℕ} (small : a^2 ≤ V) (short : V < t^2) :
    a < t := by
  by_contra! h
  exact short.not_ge (le_trans (by simpa only [pow_two] using Nat.mul_le_mul h h) small)

/-- A representative that divides V fixes the other factor uniquely.
This implication needs neither a size bound nor coprimality of r. -/
theorem weightedOfSmallPair {t r V : ℕ} (unit : t.Coprime V)
    (pair : SmallPair t r V) : WeightedHit t r V := by
  obtain ⟨a, b, _, _, _, _, hit, prod, left | right⟩ := pair
  · obtain ⟨_, dvd⟩ := left
    have cop := unit.of_dvd_right dvd
    obtain ⟨v, fac⟩ := dvd
    rw [fac] at prod
    have same : b ≡ v [MOD t] := Nat.ModEq.cancel_left_of_coprime cop prod
    exact ⟨a, v, fac.symm, Nat.modEq_zero_iff_dvd.mp
      ((same.symm.add_left (r*a)).trans hit.modEq_zero_nat)⟩
  · obtain ⟨_, dvd⟩ := right
    have cop := unit.of_dvd_right dvd
    obtain ⟨u, fac⟩ := dvd
    rw [Nat.mul_comm] at fac
    rw [fac] at prod
    have same : a ≡ u [MOD t] := Nat.ModEq.cancel_right_of_coprime cop prod
    exact ⟨u, b, fac.symm, Nat.modEq_zero_iff_dvd.mp
      (((same.symm.mul_left r).add_right b).trans hit.modEq_zero_nat)⟩

/-- Below t², the smaller factor equals its own least positive residue.
The weight r may be arbitrary. -/
theorem weightedIffSmallPair {t r V : ℕ} (ht : 2 ≤ t) (unit : t.Coprime V)
    (short : V < t^2) : WeightedHit t r V ↔ SmallPair t r V := by
  refine ⟨?_, weightedOfSmallPair unit⟩
  rintro ⟨u, v, product, hit⟩
  have hu : u ∣ V := ⟨v, product.symm⟩
  have hv : v ∣ V := ⟨u, by rw [Nat.mul_comm, product]⟩
  have ru := Nat.mod_modEq u t
  have rv := Nat.mod_modEq v t
  refine ⟨u % t, v % t, nonzeroMod ht unit hu, Nat.mod_lt u (by omega),
    nonzeroMod ht unit hv, Nat.mod_lt v (by omega),
    Nat.modEq_zero_iff_dvd.mp (((ru.mul_left r).add rv).trans hit.modEq_zero_nat),
    by rw [← product]; exact ru.mul rv, ?_⟩
  rcases le_total u v with order | order
  · have small := smallerSquare order product
    rw [Nat.mod_eq_of_lt (belowModulus small short)]
    exact Or.inl ⟨small, hu⟩
  · have small := smallerSquare order (show v*u = V by rw [Nat.mul_comm, product])
    rw [Nat.mod_eq_of_lt (belowModulus small short)]
    exact Or.inr ⟨small, hv⟩

/-- The product is only prescribed modulo t. This turns the pair test
into a quadratic root test on the first residue. -/
theorem residueIffQuadratic {p t d h r V a b : ℕ} (unit : t.Coprime d)
    (table : 4*(h*r*V) = d^2+p*t) (same : a*b ≡ V [MOD t]) :
    t ∣ r*a+b ↔ t ∣ 4*h*r^2*a^2+d^2 := by
  have prod : 4*h*r*a*b ≡ d^2 [MOD t] := by
    rw [Nat.mul_assoc (4*h*r) a b]
    apply (same.mul_left _).trans
    rw [show 4*h*r*V = d^2+p*t by rw [← table]; ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have cop : t.Coprime (4*h*r*a*b) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, prod.gcd_eq, Nat.gcd_comm]
    exact unit.pow_right 2
  have cancel := (Nat.coprime_mul_iff_right.mp cop).1
  have link : 4*h*r*a*(r*a+b) ≡ 4*h*r^2*a^2+d^2 [MOD t] := by
    rw [Nat.mul_add, show 4*h*r*a*(r*a) = 4*h*r^2*a^2 by ring]
    exact prod.add_left _
  constructor
  · intro hit
    exact Nat.modEq_zero_iff_dvd.mp (link.symm.trans
      (hit.trans (Nat.dvd_mul_left _ _)).modEq_zero_nat)
  · intro hit
    exact cancel.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp
      (link.trans hit.modEq_zero_nat))

/-- There is no short-range hypothesis in the one-factor criterion.
Either orientation of the smaller factor can carry the weight. -/
theorem weightedIffSmallFactor {p t d h r V : ℕ} (unit : t.Coprime d)
    (table : 4*(h*r*V) = d^2+p*t) :
    WeightedHit t r V ↔ ∃ x : ℕ, x ∣ V ∧ x^2 ≤ V ∧
      (t ∣ 4*h*r^2*x^2+d^2 ∨ t ∣ 4*h*x^2+d^2) := by
  have left {u v : ℕ} (fac : u*v = V) :
      t ∣ r*u+v ↔ t ∣ 4*h*r^2*u^2+d^2 :=
    residueIffQuadratic unit table (by rw [fac])
  have right {u v : ℕ} (fac : u*v = V) :
      t ∣ r*u+v ↔ t ∣ 4*h*v^2+d^2 := by
    have tab : 4*(h*v*(r*u)) = d^2+p*t := by rw [← table, ← fac]; ring
    rw [rootIffSum unit tab, Nat.add_comm]
  constructor
  · rintro ⟨u, v, fac, hit⟩
    rcases le_total u v with order | order
    · exact ⟨u, ⟨v, fac.symm⟩, smallerSquare order fac, Or.inl ((left fac).mp hit)⟩
    · have rev : v*u = V := by rw [Nat.mul_comm, fac]
      exact ⟨v, ⟨u, rev.symm⟩, smallerSquare order rev, Or.inr ((right fac).mp hit)⟩
  · rintro ⟨x, ⟨y, fac⟩, _, first | second⟩
    · exact ⟨x, y, fac.symm, (left fac.symm).mpr first⟩
    · have rev : y*x = V := by rw [Nat.mul_comm, ← fac]
      exact ⟨y, x, rev, (right rev).mpr second⟩

/-- A successful test gives a genuine completion of the selected table.
The coefficient h plays the role of the unused factor. -/
theorem recoverWeighted {p t d h r V : ℕ} (hp : 0 < p) (hN : 0 < h*r*V)
    (unit : t.Coprime d) (table : 4*(h*r*V) = d^2+p*t) (integral : d^2 ∣ p*(h*r*V))
    (hit : WeightedHit t r V) :
    ∃ y z, Decomposition p (p*(h*r*V)/d^2) y z := by
  obtain ⟨u, v, fac, sum⟩ := hit
  have split : h*r*V = h*(r*u)*v := by rw [← fac]; ring
  have tab : 4*(h*(r*u)*v) = d^2+p*t := by rw [← split, table]
  exact ⟨_, _, recover hp hN unit table integral split ((rootIffSum unit tab).mpr sum)⟩

end ErdosStraus.SmallRepresentatives
