import ShortNegativeFraction

/-! # An external multiplier for a negative continued fraction

The four integer identities supply a new denominator q*K and a new first
remainder s+q. The hypothesis on X is sufficient for the negative sign.
No assertion about existence of these data for a given prime is made.
-/

namespace ErdosStraus.ExternalMultiplier

open ErdosStraus.Upstream ErdosStraus.ContinuantSign
open ErdosStraus.ShortNegativeFraction

variable {p q s i e K L X : ℕ}

/-- The two factors are M = i + q and n = s + q. -/
theorem determinant (gap : s = i+e) (inv : s*i = e*q+1) (mult : K = q+2*s) :
    (i+q)*(s+q) = q*K+1 := by
  calc
    _ = s*i+i*q+q*s+q*q := by ring
    _ = _ := by rw [inv, mult, gap]; ring

theorem shift (external : L+1 = K*X) (first : p+s = L*q) :
    p+(s+q) = q*K*X := by
  calc
    _ = (L+1)*q := by rw [← Nat.add_assoc,first]; ring
    _ = _ := by rw [external]; ring

theorem triple (gap : s = i+e) (inv : s*i = e*q+1) (mult : K = q+2*s)
    (external : L+1 = K*X) (first : p+s = L*q) :
    (i+q)*(s+q)*X = p+(s+q)+X := by
  rw [determinant gap inv mult, Nat.add_mul, Nat.one_mul, shift external first]

/-- The product itself, without reducing it modulo p, is a bounded
witness with exact first remainder s+q. -/
theorem witness (hp : p.Prime) (r : p % 4 = 1)
    (gap : s = i+e) (inv : s*i = e*q+1) (mult : K = q+2*s)
    (external : L+1 = K*X) (first : p+s = L*q) (four : 4 ∣ X) :
    2 ≤ q*K ∧ q*K < p ∧ jacobiSym ((q*K : ℕ) : ℤ) p = -1 ∧
      q*K - p % (q*K) = s+q ∧ s+q ∣ q*K+1 := by
  have det := determinant gap inv mult
  have eq := shift external first
  have neg := (signIff hp r (triple gap inv mult external first)).mpr
    (Or.inr (Or.inr (Or.inl four)))
  rw [det,Nat.add_sub_cancel] at neg
  have hi := Nat.pos_of_mul_pos_left (by omega : 0 < s*i)
  have hs := Nat.pos_of_mul_pos_right (by omega : 0 < s*i)
  have hq := Nat.pos_of_mul_pos_left (by have := hp.pos; omega : 0 < L*q)
  have hx := Nat.pos_of_mul_pos_left (by omega : 0 < K*X)
  have lower := Nat.mul_le_mul_right (s+q) (show 2 ≤ i+q by omega)
  have small : s+q < q*K := by omega
  have upper := Nat.mul_le_mul_left (q*K) (Nat.le_of_dvd hx four)
  have repr : p = (q*K - (s+q)) + q*K*(X-1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have rem : p % (q*K) = q*K - (s+q) := by
    rw [repr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : q*K-(s+q) < q*K)]
  exact ⟨by omega, by omega, neg, by omega, ⟨i+q, by rw [← det,Nat.mul_comm]⟩⟩

theorem hasShort (hp : p.Prime) (r : p % 4 = 1)
    (gap : s = i+e) (inv : s*i = e*q+1) (mult : K = q+2*s)
    (external : L+1 = K*X) (first : p+s = L*q) (four : 4 ∣ X) :
    HasShort p := by
  obtain ⟨lo,hi,neg,rem,dvd⟩ := witness hp r gap inv mult external first four
  exact ⟨q*K,lo,hi,neg,by rw [rem]; exact dvd⟩

theorem ordered (hp : p.Prime) (r : p % 4 = 1)
    (gap : s = i+e) (inv : s*i = e*q+1) (mult : K = q+2*s)
    (external : L+1 = K*X) (first : p+s = L*q) (four : 4 ∣ X) :
    OrderedTarget p :=
  orderedOfShort hp r (hasShort hp r gap inv mult external first four)

end ErdosStraus.ExternalMultiplier
