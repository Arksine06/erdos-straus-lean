import UniversalGlue

/-!
# Strict order for prime inputs congruent to one modulo four

If two denominators coincide at t and the remaining one is s, clearing
and cancelling t gives (2t - p)(4s - p) = p^2. Both factors are positive.
The second is 3 modulo 4, which no divisor of p^2 can be when p is a
prime congruent to 1 modulo 4. We use the divisor property of a prime.
-/

namespace ErdosStraus.Order
open ErdosStraus.Universal

private theorem squareDivisor {p d : Nat} (r : p % 4 = 1)
    (primeDivisors : ∀ a, a ∣ p → a = 1 ∨ a = p)
    (hd : d ∣ p * p) : d % 4 = 1 := by
  have hp : 0 < p := by omega
  rcases primeDivisors _ (Nat.gcd_dvd_left p d) with hc | hg
  · have cop : Nat.Coprime d p := (show Nat.Coprime p d from hc).symm
    rcases primeDivisors _ (cop.dvd_of_dvd_mul_left hd) with h | h
    · simp [h]
    · simpa [h] using r
  · have hpd := Nat.gcd_dvd_right p d
    rw [hg] at hpd
    obtain ⟨e, rfl⟩ := hpd
    rcases primeDivisors _ (Nat.dvd_of_mul_dvd_mul_left hp hd) with h | h
    · simpa [h] using r
    · rw [h, Nat.mul_mod, r]

private theorem noRepeated {p t s : Nat} (r : p % 4 = 1)
    (primeDivisors : ∀ a, a ∣ p → a = 1 ∨ a = p) :
    ¬ Decomposition p t t s := by
  rintro ⟨ht, _, hs, he⟩
  have hp : 0 < p := by omega
  have h : 4*t*s=p*(t+2*s) := by
    apply Nat.eq_of_mul_eq_mul_left ht
    grind
  have h4 : p < 4*s := by
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    have hpos : 0 < p*s := Nat.mul_pos hp hs
    grind
  have h2 : p < 2*t := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*s)
    have hpos : 0 < p*t := Nat.mul_pos hp ht
    grind
  have e4 : 4*s-p+p=4*s := by omega
  have e2 : 2*t-p+p=2*t := by omega
  have factored : (4*s-p)*(2*t-p)=p*p := by grind
  have hdiv : 4*s-p ∣ p*p := ⟨2*t-p, factored.symm⟩
  have hr := squareDivisor r primeDivisors hdiv
  omega

private theorem swapFirst {p x y z : Nat} (h : Decomposition p x y z) :
    Decomposition p y x z := by
  obtain ⟨hx,hy,hz,he⟩ := h
  exact ⟨hy,hx,hz,by grind⟩

private theorem swapLast {p x y z : Nat} (h : Decomposition p x y z) :
    Decomposition p x z y := by
  obtain ⟨hx,hy,hz,he⟩ := h
  exact ⟨hx,hz,hy,by grind⟩

/-- At a prime congruent to one modulo four, the three denominators
of every positive decomposition are already pairwise distinct. -/
theorem pairwiseDistinct {p x y z : Nat} (r : p % 4 = 1)
    (primeDivisors : ∀ a, a ∣ p → a = 1 ∨ a = p) (h : Decomposition p x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact noRepeated r primeDivisors h
  · rintro rfl
    exact noRepeated r primeDivisors (swapLast h)
  · rintro rfl
    exact noRepeated r primeDivisors (swapLast (swapFirst h) |> swapFirst)

/-- Sort a supplied witness while keeping exactly the same denominators. -/
theorem sortDistinct {p x y z : Nat} (h : Decomposition p x y z)
    (hd : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    ∃ a b c, a < b ∧ b < c ∧ Decomposition p a b c := by
  by_cases hxy : x < y
  · by_cases hyz : y < z
    · exact ⟨_, _, _, hxy, hyz, h⟩
    · by_cases hxz : x < z
      · exact ⟨_, _, _, hxz, by omega, swapLast h⟩
      · exact ⟨_, _, _, by omega, hxy, swapFirst (swapLast h)⟩
  · by_cases hxz : x < z
    · exact ⟨_, _, _, by omega, hxz, swapFirst h⟩
    · by_cases hyz : y < z
      · exact ⟨_, _, _, hyz, by omega, swapLast (swapFirst h)⟩
      · exact ⟨_, _, _, by omega, by omega, swapFirst (swapLast (swapFirst h))⟩

/-- The strict-order condition in the upstream problem follows on this
prime branch from any positive decomposition. -/
theorem strictOfPrimeDivisors {p x y z : Nat} (r : p % 4 = 1)
    (primeDivisors : ∀ a, a ∣ p → a = 1 ∨ a = p) (h : Decomposition p x y z) :
    ∃ a b c, a < b ∧ b < c ∧ Decomposition p a b c :=
  sortDistinct h (pairwiseDistinct r primeDivisors h)

/-- A positive multiple preserves strict order as well as the equation. -/
theorem scaleStrict {n x y z k : Nat} (hk : 0 < k)
    (hxy : x < y) (hyz : y < z) (h : Decomposition n x y z) :
    k*x < k*y ∧ k*y < k*z ∧ Decomposition (k*n) (k*x) (k*y) (k*z) :=
  ⟨(Nat.mul_lt_mul_left hk).mpr hxy, (Nat.mul_lt_mul_left hk).mpr hyz, scale hk h⟩

end ErdosStraus.Order
