import PellDivisibility
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# A Jacobi symbol for the three-entry transfer

Let p = mnX - n - X be a prime congruent to one modulo four. The five
divisibility alternatives of PellDivisibility are detected by one
negative Jacobi symbol. The proof reduces to reciprocity for two odd
integers and checks the resulting choices modulo four.
-/

namespace ErdosStraus.ContinuantSign

open ErdosStraus.Upstream ErdosStraus.PellDivisibility

variable {p m n X q r a b : ℕ}

private theorem shift (u v w : ℤ) (d : ℕ) (h : u = v + w * d) :
    jacobiSym u d = jacobiSym v d := by
  apply jacobiSym.mod_left'
  rw [h, Int.add_mul_emod_self_right]

private theorem swapFactors {a b d : ℕ} (h : a * b = d + 1) :
    jacobiSym (a : ℤ) d = jacobiSym (b : ℤ) d := by
  have hu : jacobiSym (a : ℤ) d * jacobiSym (b : ℤ) d = 1 := by
    rw [← jacobiSym.mul_left, ← Nat.cast_mul, h, Nat.cast_add, Nat.cast_one,
      shift _ 1 1 d (by ring), jacobiSym.one_left]
  rcases jacobiSym.trichotomy (a : ℤ) d with h0 | h1 | h2 <;>
    simp [*] at hu <;> omega

private theorem reciprocalPair (ha : a % 2 = 1) (hb : b % 2 = 1)
    (nonzero : jacobiSym (-(b : ℤ)) a ≠ 0) :
    jacobiSym (-(a : ℤ)) b * jacobiSym (-(b : ℤ)) a = -1 ↔
      a % 4 = 3 ∨ b % 4 = 3 := by
  have neg (x : ℕ) {y : ℕ} (hy : y % 2 = 1) :
      jacobiSym (-(x : ℤ)) y =
        (if y % 4 = 1 then 1 else -1) * jacobiSym (x : ℤ) y := by
    rw [← neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one (Nat.odd_iff.mpr hy),
      ZMod.χ₄_nat_eq_if_mod_four, hy]
    simp
  have unit : jacobiSym (b : ℤ) a ≠ 0 := by
    intro bad
    rw [neg b ha, bad, mul_zero] at nonzero
    exact nonzero rfl
  rw [neg a hb, neg b ha, ← jacobiSym.quadratic_reciprocity_if ha hb]
  rcases (jacobiSym.trichotomy (b : ℤ) a).resolve_left unit with h | h <;>
    rcases Nat.odd_mod_four_iff.mp ha with a1 | a3 <;>
    rcases Nat.odd_mod_four_iff.mp hb with b1 | b3 <;> simp [*]

private theorem primeShift {a b k : ℕ} (hr : p % 4 = 1) (ha : a % 2 = 1)
    (eq : p + b = k * a) : jacobiSym (a : ℤ) p = jacobiSym (-(b : ℤ)) a := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr ha) hr]
  apply shift _ _ (k : ℤ)
  rw [← Nat.cast_mul, ← eq, Nat.cast_add]
  ring

private theorem negativeAdjacent {k : ℕ} (h : k * a = q + 1) :
    jacobiSym (-(q : ℤ)) a = 1 := by
  rw [shift _ 1 (-(k : ℤ)) a, jacobiSym.one_left]
  rw [neg_mul, ← Nat.cast_mul, h, Nat.cast_add, Nat.cast_one]
  ring

private theorem oddQuotient (hr : p % 4 = 1) (left : m * n = q + 1)
    (right : p + n = X * q) (hq : q % 2 = 1) :
    (n % 2 = 1 → (jacobiSym (q : ℤ) p = -1 ↔ n % 4 = 3 ∨ q % 4 = 3)) ∧
    (m % 2 = 1 → (jacobiSym (q : ℤ) p = -1 ↔ m % 4 = 3 ∨ q % 4 = 3)) := by
  rw [primeShift hr hq right]
  constructor
  · intro hn
    have hu := negativeAdjacent left
    simpa only [hu, mul_one] using reciprocalPair hn hq (by rw [hu]; decide)
  · intro hm
    have hu := negativeAdjacent ((Nat.mul_comm n m).trans left)
    have flip : jacobiSym (-(n : ℤ)) q = jacobiSym (-(m : ℤ)) q := by
      rw [← neg_one_mul, ← neg_one_mul (m : ℤ), jacobiSym.mul_left, jacobiSym.mul_left,
        swapFactors left]
    rw [flip]
    simpa only [hu, mul_one] using reciprocalPair hm hq (by rw [hu]; decide)

private theorem oddEnds (hp : p.Prime) (hr : p % 4 = 1)
    (eq : m * n * X = p + n + X) (left : p + n = X * q) (right : p + X = n * r)
    (hn : n % 2 = 1) (hx : X % 2 = 1) :
    jacobiSym (q : ℤ) p = -1 ↔ n % 4 = 3 ∨ X % 4 = 3 := by
  have unit : p.Coprime X := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dvd
    have pn : p ∣ n := (Nat.dvd_add_iff_right (dvd_refl p)).mpr
      (left.symm ▸ dvd_mul_of_dvd_left dvd q)
    have h1 := Nat.le_of_dvd (by omega : 0 < X) dvd
    have h2 := Nat.le_of_dvd (by omega : 0 < n) pn
    have h3 := hp.two_le
    have h4 := Nat.mul_le_mul_left n (by omega : 4 ≤ X)
    have h5 := Nat.mul_le_mul_right X (by omega : 4 ≤ n)
    have h6 : 0 < m := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
      (by omega : 0 < m * n * X))
    have h7 := Nat.mul_le_mul_right (n * X) (show 1 ≤ m from h6)
    rw [one_mul, ← mul_assoc] at h7
    omega
  have hs : jacobiSym (X : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by
    simpa [Int.gcd] using unit.symm.gcd_eq_one)
  have rel : jacobiSym (X : ℤ) p * jacobiSym (q : ℤ) p = jacobiSym (n : ℤ) p := by
    rw [← jacobiSym.mul_left, ← Nat.cast_mul, ← left, Nat.cast_add]
    apply shift _ _ 1
    ring
  have prod : jacobiSym (q : ℤ) p =
      jacobiSym (-(n : ℤ)) X * jacobiSym (-(X : ℤ)) n := by
    rw [← primeShift hr hx (left.trans (Nat.mul_comm X q)),
      ← primeShift hr hn (right.trans (Nat.mul_comm n r)), ← rel, ← mul_assoc, ← sq, hs,
      one_mul]
  rw [prod]
  apply reciprocalPair hn hx
  rw [← primeShift hr hn (right.trans (Nat.mul_comm n r))]
  have unitN : p.Coprime n := by
    apply hp.coprime_iff_not_dvd.mpr
    intro pn
    have px : p ∣ X := (Nat.dvd_add_iff_right (dvd_refl p)).mpr
      (by rw [right]; exact dvd_mul_of_dvd_left pn r)
    exact hp.coprime_iff_not_dvd.mp unit px
  exact fun bad => (jacobiSym.eq_zero_iff.mp bad).2
    (by simpa [Int.gcd] using unitN.symm.gcd_eq_one)

private def matchPair (a b : ℕ) (flag : Prop) : Prop :=
  a % 2 = 1 ∧ b % 2 = 1 ∧ ((a % 4 = 3 ∨ b % 4 = 3) ↔ flag)

private theorem choices : ∀ m n x : Fin 4,
    (((m.val * n.val) % 4) * x.val) % 4 = ((1 + n.val) % 4 + x.val) % 4 →
    let q := (m.val * n.val + 3) % 4
    let r := (m.val * x.val + 3) % 4
    let flag := m.val = 0 ∨ n.val = 0 ∨ x.val = 0 ∨
      (m.val * n.val) % 4 = 1 ∨ (m.val * x.val) % 4 = 1
    matchPair n.val x.val flag ∨ matchPair n.val q flag ∨ matchPair m.val q flag ∨
      matchPair x.val r flag ∨ matchPair m.val r flag := by
  unfold matchPair
  decide

private theorem branches (hr : p % 4 = 1) (eq : m * n * X = p + n + X)
    (l : m * n = q + 1) (h : m * X = r + 1) :
    let flag := 4 ∣ m ∨ 4 ∣ n ∨ 4 ∣ X ∨ (m * n) % 4 = 1 ∨ (m * X) % 4 = 1
    matchPair n X flag ∨ matchPair n q flag ∨ matchPair m q flag ∨
      matchPair X r flag ∨ matchPair m r flag := by
  have mod := congrArg (· % 4) eq
  change m * n * X % 4 = (p + n + X) % 4 at mod
  rw [Nat.mul_mod, Nat.mul_mod m n, Nat.add_mod, Nat.add_mod p n, hr] at mod
  have lookup := choices ⟨m % 4, by omega⟩ ⟨n % 4, by omega⟩ ⟨X % 4, by omega⟩ mod
  have hq : (m % 4 * (n % 4) + 3) % 4 = q % 4 := by
    have h1 : (m % 4 * (n % 4)) % 4 = (q + 1) % 4 := by rw [← Nat.mul_mod, l]
    omega
  have hr' : (m % 4 * (X % 4) + 3) % 4 = r % 4 := by
    have h1 : (m % 4 * (X % 4)) % 4 = (r + 1) % 4 := by rw [← Nat.mul_mod, h]
    omega
  dsimp only at lookup
  rw [hq, hr', ← Nat.mul_mod m n, ← Nat.mul_mod m X] at lookup
  simpa only [matchPair, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),
    Nat.dvd_iff_mod_eq_zero] using lookup

/-- A single sign detects the five congruences for an arbitrary
positive three-entry determinant equal to the given prime. -/
theorem signIff (hp : p.Prime) (hr : p % 4 = 1) (eq : m * n * X = p + n + X) :
    jacobiSym ((m * n - 1 : ℕ) : ℤ) p = -1 ↔
      4 ∣ m ∨ 4 ∣ n ∨ 4 ∣ X ∨ (m * n) % 4 = 1 ∨ (m * X) % 4 = 1 := by
  let q := m * n - 1
  let r := m * X - 1
  have prod : 0 < m * n * X := by have := hp.pos; omega
  have hmn := Nat.pos_of_mul_pos_right prod
  have hmx := Nat.mul_pos (Nat.pos_of_mul_pos_right hmn) (Nat.pos_of_mul_pos_left prod)
  have l : m * n = q + 1 := by unfold q; omega
  have h : m * X = r + 1 := by unfold r; omega
  have left : p + n = X * q := by
    have aux : X * q + X = p + n + X := by
      calc
        _ = X * (q + 1) := by ring
        _ = _ := by rw [← l, ← eq]; ring
    omega
  have right : p + X = n * r := by
    have aux : n * r + n = p + n + X := by
      calc
        _ = n * (r + 1) := by ring
        _ = _ := by rw [← h, ← eq]; ring
    omega
  have pair : q * r = m * p + 1 := by
    have aux : q * r + q = m * p + (q + 1) := by
      calc
        _ = q * (r + 1) := by ring
        _ = m * (X * q) := by rw [← h]; ring
        _ = _ := by rw [← left, Nat.mul_add, l]
    omega
  have flip : jacobiSym (q : ℤ) p = jacobiSym (r : ℤ) p := by
    have unit : jacobiSym (q : ℤ) p * jacobiSym (r : ℤ) p = 1 := by
      rw [← jacobiSym.mul_left, ← Nat.cast_mul, pair, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul, shift _ 1 (m : ℤ) p (by ring), jacobiSym.one_left]
    rcases jacobiSym.trichotomy (q : ℤ) p with h0 | h1 | h2 <;>
      simp only [*, zero_mul, one_mul, neg_one_mul] at unit <;> omega
  rcases branches hr eq l h with
    ⟨hn, hx, cc⟩ | ⟨hn, hq, cc⟩ | ⟨hm, hq, cc⟩ | ⟨hx, hr', cc⟩ | ⟨hm, hr', cc⟩
  · exact (oddEnds hp hr eq left right hn hx).trans cc
  · exact ((oddQuotient hr l left hq).1 hn).trans cc
  · exact ((oddQuotient hr l left hq).2 hm).trans cc
  · exact (iff_of_eq (congrArg (· = -1) flip)).trans
      (((oddQuotient hr h right hr').1 hx).trans cc)
  · exact (iff_of_eq (congrArg (· = -1) flip)).trans
      (((oddQuotient hr h right hr').2 hm).trans cc)

/-- The negative sign at one determinant produces the ordered target. -/
theorem orderedOfSign (hp : p.Prime) (hr : p % 4 = 1) (eq : m * n * X = p + n + X)
    (neg : jacobiSym ((m * n - 1 : ℕ) : ℤ) p = -1) : OrderedTarget p :=
  orderedOfPolynomial hp hr eq ((signIff hp hr eq).mp neg)

/-- The sign test gives a sufficient family for the universal target.
The existence of such a determinant for every prime is left open. -/
theorem upstreamOfNegativeSigns
    (supply : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      ∃ m n X : ℕ, m * n * X = p + n + X ∧ jacobiSym ((m * n - 1 : ℕ) : ℤ) p = -1) :
    ∀ n : ℕ, 2 < n → OrderedTarget n := by
  apply upstreamOfPolynomial
  intro p hp hr
  obtain ⟨m, n, X, eq, neg⟩ := supply p hp hr
  exact ⟨m, n, X, eq, (signIff hp hr eq).mp neg⟩

end ErdosStraus.ContinuantSign
