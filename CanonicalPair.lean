import CrossTable

/-! # Lifts of a pair of residues

For fixed g, a divisor of g can only occur on one of two one-sided lifts.
The algebra below does not need the representatives to be minimal.
The last two theorems turn a successful lift into actual denominators.
-/

namespace ErdosStraus.CanonicalPair

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p g m s H y J a i j : ℕ}

/-- The two exact coordinates of the common target H. -/
theorem coordinates (hg : 0 < g) (left : p*m+1 = 4*g*y)
    (right : p+s = 4*g*J) (det : 4*g*H+1 = m*s) :
    y + H = m*J ∧ s*y = p*H + J := by
  have pos : 0 < 4*g := by omega
  constructor
  · apply Nat.eq_of_mul_eq_mul_left pos
    calc
      _ = (p*m+1) + 4*g*H := by rw [left]; ring
      _ = m*p + (4*g*H+1) := by ring
      _ = m*(p+s) := by rw [det]; ring
      _ = _ := by rw [right]; ring
  · apply Nat.eq_of_mul_eq_mul_left pos
    calc
      _ = s*(4*g*y) := by ring
      _ = p*(m*s)+s := by rw [← left]; ring
      _ = 4*g*(p*H)+(p+s) := by rw [← det]; ring
      _ = _ := by rw [right]; ring

/-- Expansion before using the divisor bound. -/
theorem expansion (hg : 0 < g) (det : 4*g*H+1 = m*s) :
    (m+4*g*i)*(s+4*g*j) = 4*g*a+1 ↔
    a = H + i*s + j*m + 4*g*i*j := by
  have eq : (m+4*g*i)*(s+4*g*j) = 4*g*(H + i*s + j*m + 4*g*i*j)+1 := by
    calc
      _ = m*s + 4*g*(i*s+j*m+4*g*i*j) := by ring
      _ = _ := by rw [← det]; ring
  rw [eq, Nat.add_right_cancel_iff]
  exact ⟨fun h => (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*g) h).symm,
    fun h => by rw [h]⟩

/-- A divisor of g is too small to allow two strictly positive lifts. -/
theorem oneSide (hg : 0 < g) (det : 4*g*H+1 = m*s) (div : a ∣ g)
    (hit : (m+4*g*i)*(s+4*g*j) = 4*g*a+1) :
    i = 0 ∨ j = 0 := by
  have eq := (expansion hg det).mp hit
  have small := Nat.le_of_dvd hg div
  by_cases hi : i = 0
  · exact Or.inl hi
  by_cases hj : j = 0
  · exact Or.inr hj
  have big : 4*g ≤ 4*g*i*j :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi))
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj))
  omega

/-- The two tails and their common endpoint are the only possibilities. -/
theorem liftIff (hg : 0 < g) (det : 4*g*H+1 = m*s) (div : a ∣ g) :
    (m+4*g*i)*(s+4*g*j) = 4*g*a+1 ↔
    (j = 0 ∧ a = H + i*s) ∨ (i = 0 ∧ a = H + j*m) := by
  constructor
  · intro hit
    have eq := (expansion hg det).mp hit
    rcases oneSide hg det div hit with h | h
    · exact Or.inr ⟨h, by simpa [h] using eq⟩
    · exact Or.inl ⟨h, by simpa [h] using eq⟩
  · intro h
    apply (expansion hg det).mpr
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- For least positive representatives H is strictly below both moduli. -/
theorem belowBoth (det : 4*g*H+1 = m*s) (hm : m < 4*g) (hs : s < 4*g) :
    H < m ∧ H < s := by
  constructor
  · by_contra! h
    have b : m*s ≤ H*(4*g) := Nat.mul_le_mul h hs.le
    rw [Nat.mul_comm H] at b
    omega
  · by_contra! h
    have b : m*s ≤ 4*g*H := Nat.mul_le_mul hm.le h
    omega

/-- Below both moduli the only allowed lift is the common endpoint. -/
theorem centerIff (hg : 0 < g) (det : 4*g*H+1 = m*s) (div : a ∣ g)
    (am : a < m) (as' : a < s) :
    (m+4*g*i)*(s+4*g*j) = 4*g*a+1 ↔ i = 0 ∧ j = 0 ∧ a = H := by
  rw [liftIff hg det div]
  constructor
  · rintro (⟨hj, ha⟩ | ⟨hi, ha⟩)
    · have hi : i = 0 := by
        by_contra ne
        have b : s ≤ i*s := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ne)
        omega
      exact ⟨hi, hj, by simpa [hi] using ha⟩
    · have hj : j = 0 := by
        by_contra ne
        have b : m ≤ j*m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ne)
        omega
      exact ⟨hi, hj, by simpa [hj] using ha⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- A common target below both moduli leaves no choice of sign or offset
when the positive factor is below both moduli as well. -/
theorem centerModIff (det : 4*g*H+1 = m*s) (hm : m < 4*g) (hs : s < 4*g)
    (am : a < m) (as' : a < s) :
    (a ≡ H [MOD m] ∨ a ≡ H [MOD s]) ↔ a = H := by
  obtain ⟨hm', hs'⟩ := belowBoth det hm hs
  simp [Nat.ModEq, Nat.mod_eq_of_lt am, Nat.mod_eq_of_lt as',
    Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hs']

/-- An actual divisor at either tail gives an explicit third denominator.
The case i = j = 0 recovers X = g*J and N = g*y at the common endpoint. -/
theorem recover (hp : 0 < p) (hg : 0 < g) (left : p*m+1 = 4*g*y)
    (right : p+s = 4*g*J) (det : 4*g*H+1 = m*s) (div : a ∣ g)
    (hit : (j = 0 ∧ a = H + i*s) ∨ (i = 0 ∧ a = H + j*m)) :
    Decomposition p (g*(J+j)) (p*(g*(y+p*i))) ((g/a)*(y+p*i)*(J+j)) := by
  have e := (liftIff hg det div).mpr hit
  have l : 4*(g*(y+p*i)) = p*(m+4*g*i)+1 := by
    calc
      _ = 4*g*y+4*g*i*p := by ring
      _ = _ := by rw [← left]; ring
  have r : 4*(g*(J+j)) = p+(s+4*g*j) := by
    calc
      _ = 4*g*J+4*g*j := by ring
      _ = _ := by rw [← right]; ring
  have d : 4*(g*a)+1 = (m+4*g*i)*(s+4*g*j) := by rw [e]; ring
  apply (ErdosStraus.CrossTable.fixedThirdIff hp (by omega) (by omega) l r d).mpr
  calc
    _ = g*(a*(g/a))*(y+p*i)*(J+j) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' div]; ring

/-- The same witness yields the strictly ordered rational target for primes. -/
theorem orderedOfLift (prime : p.Prime) (res : p % 4 = 1)
    (hg : 0 < g) (left : p*m+1 = 4*g*y) (right : p+s = 4*g*J)
    (det : 4*g*H+1 = m*s) (div : a ∣ g)
    (hit : (j = 0 ∧ a = H + i*s) ∨ (i = 0 ∧ a = H + j*m)) :
    OrderedTarget p := by
  apply (strictIffOrderedTarget prime.pos).mp
  exact ErdosStraus.Order.strictOfPrimeDivisors res
    (fun _ h => (Nat.dvd_prime prime).mp h) (recover prime.pos hg left right det div hit)

end ErdosStraus.CanonicalPair
