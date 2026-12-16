import FixedRowThree
import ShortNegativeFraction

/-!
# Exact integer tests for a denominator ratio p*k to one

The complementary factor acts differently at the two targets. At -p
it supplies another index for the same input. At -1 it gives the
opposite end of a negative continued fraction. These equivalences do
not assert existence of a successful index.
-/

namespace ErdosStraus.RatioExchange

open ErdosStraus.Universal ErdosStraus.Upstream ErdosStraus.FixedRowThree
open ErdosStraus.ContinuantSign ErdosStraus.ShortNegativeFraction

variable {p k c Q D T : ℕ}

/-- The first test becomes symmetric in k and D. -/
theorem firstBalance (prod : Q*D = p*k+1) (step : p+Q = 4*c*k) :
    4*c*k*D = p*(k+D)+1 := by
  rw [← step, Nat.add_mul, prod]
  ring

/-- Extract the first divisor from the symmetric equation. -/
theorem firstFactor (balance : 4*c*k*D = p*(k+D)+1) :
    ∃ Q : ℕ, 0 < Q ∧ Q*D = p*k+1 ∧ p+Q = 4*c*k := by
  have h : p*D < 4*c*k*D := by rw [balance, Nat.mul_add]; omega
  have lt := Nat.lt_of_mul_lt_mul_right h
  obtain ⟨Q,eq⟩ := Nat.exists_eq_add_of_le lt.le
  rw [eq, Nat.add_mul, Nat.mul_add] at balance
  exact ⟨Q,by omega,by omega,eq.symm⟩

/-- Exchanging the index and its complementary factor at the first
target preserves the coefficient c. Both factors divide p^2+4c. -/
theorem firstExchange (prod : Q*D = p*k+1) (step : p+Q = 4*c*k) :
    Q*(k+D) = 4*c*k^2+1 ∧
    ∃ R : ℕ, 0 < R ∧ R*k = p*D+1 ∧ p+R = 4*c*D ∧ Q*R = p^2+4*c := by
  have bal := firstBalance prod step
  obtain ⟨R,hr,hrk,hs⟩ := firstFactor
    (show 4*c*D*k = p*(D+k)+1 by
      rw [show 4*c*D*k = 4*c*k*D by ring, bal, Nat.add_comm D k])
  constructor
  · rw [Nat.mul_add, prod, show 4*c*k^2 = (4*c*k)*k by ring, ← step]; ring
  refine ⟨R,hr,hrk,hs,?_⟩
  have eq : p*Q + Q*R = p*Q+(p^2+4*c) := by
    calc
      _ = Q*(p+R) := by ring
      _ = 4*c*(Q*D) := by rw [hs]; ring
      _ = p*(4*c*k)+4*c := by rw [prod]; ring
      _ = _ := by rw [← step]; ring
  exact Nat.add_left_cancel eq

/-- The first congruence, retaining the actual complementary factor. -/
theorem firstIff :
    (∃ Q : ℕ, Q ∣ p*k+1 ∧ 4*k ∣ p+Q) ↔
    ∃ c D : ℕ, 0 < c ∧ 0 < D ∧ 4*c*k*D = p*(k+D)+1 := by
  constructor
  · rintro ⟨Q,⟨D,prod⟩,⟨c,step⟩⟩
    have h := firstBalance prod.symm (show p+Q = 4*c*k by rw [step]; ring)
    have pos : 0 < 4*c*k*D := by omega
    exact ⟨c,D,Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
      (Nat.pos_of_mul_pos_right pos)), Nat.pos_of_mul_pos_left pos,h⟩
  rintro ⟨c,D,_,_,h⟩
  obtain ⟨Q,_,prod,step⟩ := firstFactor h
  exact ⟨Q,⟨D,prod.symm⟩,⟨c,by rw [step]; ring⟩⟩

/-- At the second target both divisors have an explicit adjacent
multiple of k. The complementary quotient gives the other end. -/
theorem secondExchange (prod : Q*D = p*k+1) (step : 1+Q = 4*c*k) :
    ∃ T : ℕ, 0 < T ∧ D+1 = k*T ∧ Q*T = p+4*c ∧
      4*c*D = p+T ∧ 4*c*k*T = p+4*c+T := by
  have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < 4*c*k)
  have h : k*(4*c*D) = p*k+(D+1) := by
    calc
      _ = (4*c*k)*D := by ring
      _ = _ := by rw [← step, Nat.add_mul, Nat.one_mul, prod]; ring
  have div : k ∣ D+1 := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left k p)).mpr
    exact ⟨4*c*D,h.symm⟩
  obtain ⟨T,hs⟩ := div
  have ht : 0 < T := Nat.pos_of_mul_pos_left (by omega : 0 < k*T)
  have hd : 4*c*D = p+T := by
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [h, hs]; ring
  have eq : 4*c*k*T = p+4*c+T := by
    rw [Nat.mul_assoc (4*c), ← hs, Nat.mul_add, hd]; ring
  refine ⟨T,ht,hs,?_,hd,eq⟩
  rw [← step, Nat.add_mul, Nat.one_mul] at eq
  omega

/-- A three-entry equation produces the two factors without any
extra congruences or divisibility assumptions. -/
theorem secondFactors (hp : 0 < p) (eq : 4*c*k*T = p+4*c+T) :
    ∃ Q D : ℕ, 0 < Q ∧ 0 < D ∧ Q*D = p*k+1 ∧ 1+Q = 4*c*k ∧ D+1 = k*T := by
  have pos : 0 < 4*c*k*T := by omega
  have hc := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos))
  have hk := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  have hq : 1 < 4*c*k := by
    have := Nat.mul_le_mul_left (4*c) hk
    omega
  have hd : 1 < k*T := by
    have h : 4*c*1 < 4*c*(k*T) := by rw [← Nat.mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_left h
  obtain ⟨Q,hs⟩ := Nat.exists_eq_add_of_le hq.le
  obtain ⟨D,ht⟩ := Nat.exists_eq_add_of_le hd.le
  have aux : (1+Q)*(1+D) = (1+Q)+(1+D)+p*k := by
    calc
      _ = (4*c*k*T)*k := by rw [← hs, ← ht]; ring
      _ = _ := by rw [eq, ← hs, ← ht]; ring
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at aux
  exact ⟨Q,D,by omega,by omega,by omega,hs.symm,by omega⟩

/-- The second test is equivalent to a determinant with first
end divisible by four. -/
theorem secondIff (hp : 0 < p) :
    (∃ Q : ℕ, Q ∣ p*k+1 ∧ 4*k ∣ 1+Q) ↔
    ∃ c T : ℕ, 0 < c ∧ 0 < T ∧ 4*c*k*T = p+4*c+T := by
  constructor
  · rintro ⟨Q,⟨D,prod⟩,⟨c,step⟩⟩
    obtain ⟨T,ht,_,_,_,eq⟩ := secondExchange prod.symm
      (show 1+Q = 4*c*k by rw [step]; ring)
    exact ⟨c,T,Nat.pos_of_mul_pos_left (by omega : 0 < 4*k*c),ht,eq⟩
  rintro ⟨c,T,_,_,eq⟩
  obtain ⟨Q,D,_,_,prod,step,_⟩ := secondFactors hp eq
  exact ⟨Q,⟨D,prod.symm⟩,⟨c,by rw [step]; ring⟩⟩

/-- The second exit always yields a bounded short negative witness,
including those cases in which one entry degenerates to one. -/
theorem shortOfSecond (hp : p.Prime) (h4 : p%4 = 1)
    (prod : Q*D = p*k+1) (step : 1+Q = 4*c*k) : HasShort p := by
  obtain ⟨T,ht,_,_,_,eq⟩ := secondExchange prod step
  have pos : 0 < 4*c*k := by omega
  have triple : k*(4*c)*T = p+4*c+T := by rw [Nat.mul_comm k]; exact eq
  exact shortOfTriple hp h4 ⟨k,4*c,T,Nat.pos_of_mul_pos_left pos,
    Nat.pos_of_mul_pos_right pos,ht,triple,
    (signIff hp h4 triple).mpr (Or.inr (Or.inl (dvd_mul_right 4 c)))⟩

/-- Exact characterization of two denominators in ratio p*k to one. -/
theorem ratioIff (hp : p.Prime) :
    (∃ x t, Decomposition p x t (p*k*t)) ↔
      (∃ c D : ℕ, 0 < c ∧ 0 < D ∧ 4*c*k*D = p*(k+D)+1) ∨
      (∃ c T : ℕ, 0 < c ∧ 0 < T ∧ 4*c*k*T = p+4*c+T) := by
  have cop : Nat.Coprime (1*k) (p*k+1) := by
    rw [Nat.one_mul, Nat.add_comm (p*k), Nat.coprime_add_mul_right_right]
    simp
  have old := fixedRatioIff hp cop
  simp only [Nat.one_mul] at old
  rw [old, ← firstIff, ← secondIff hp.pos]
  constructor
  · rintro ⟨Q,h,h₁ | h₂⟩
    · exact Or.inl ⟨Q,h,h₁⟩
    · exact Or.inr ⟨Q,h,h₂⟩
  · rintro (⟨Q,h,h₁⟩ | ⟨Q,h,h₂⟩)
    · exact ⟨Q,h,Or.inl h₁⟩
    · exact ⟨Q,h,Or.inr h₂⟩

variable {a m t : ℕ}

/-- The divisor itself already guarantees that k is invertible modulo Q. -/
theorem indexCoprime (hq : Q ∣ p*k+1) : Nat.Coprime k Q := by
  apply Nat.Coprime.of_dvd_right hq
  rw [Nat.add_comm (p*k), Nat.coprime_add_mul_right_right]
  simp

/-- Complete test for moving a divisor from p*k+1 to p*m+a.
Both labels may change. -/
theorem moveFactorIff (hq : Q ∣ p*k+1) :
    Q ∣ p*m+a ↔ (a*k)%Q = m%Q := by
  obtain ⟨D,hd⟩ := hq
  constructor
  · rintro ⟨b,hb⟩
    have eq : a*k+Q*(m*D) = m+Q*(k*b) := by
      calc
        _ = a*k+m*(Q*D) := by ring
        _ = m+k*(p*m+a) := by rw [← hd]; ring
        _ = _ := by rw [hb]; ring
    rw [← Nat.add_mul_mod_self_left (a*k) Q (m*D), eq,
      Nat.add_mul_mod_self_left]
  · intro h
    rw [Nat.dvd_iff_mod_eq_zero]
    calc
      _ = (p*(a*k)+a)%Q := by
        rw [Nat.add_mod, Nat.mul_mod p m, ← h, ← Nat.mul_mod, ← Nat.add_mod]
      _ = (Q*(a*D))%Q := by
        rw [show p*(a*k)+a = a*(p*k+1) by ring, hd, show a*(Q*D) = Q*(a*D) by ring]
      _ = 0 := Nat.mul_mod_right _ _

/-- A transferred divisor at either target yields the ordered conclusion. -/
theorem orderedOfMove (hp : p.Prime) (h4 : p%4 = 1) (hq : Q ∣ p*k+1)
    (move : a*k = m+t*Q ∨ m = a*k+t*Q)
    (step : 4*c*a*m = p+Q ∨ 4*c*a*m = 1+Q) : OrderedTarget p := by
  have same : (a*k)%Q = m%Q := by
    rcases move with h | h
    · rw [h, Nat.mul_comm t, Nat.add_mul_mod_self_left]
    · rw [h, Nat.mul_comm t, Nat.add_mul_mod_self_left]
  obtain ⟨D,prod⟩ := (moveFactorIff hq).mpr same
  exact orderedFromProduct hp h4 prod.symm step

section OffDiagonal

variable {u : ℕ}

/-- Sort the two distinct labels a*k and m by size. -/
private theorem sortedMove (hk : 0 < k) (hq : Q ∣ p*k+1) (newq : Q ∣ p*m+a)
    (step : 4*c*a*m = u+Q) (miss : ¬ 4*k ∣ u+Q) :
    ∃ b t : ℕ, 0 < c ∧ 0 < b ∧ 0 < t ∧ 4*c*b*(b+t*Q) = (u+Q)*k := by
  have hQ : 0 < Q := Nat.pos_of_dvd_of_pos hq (by omega)
  have pos : 0 < 4*c*a*m := by omega
  have hm := Nat.pos_of_mul_pos_left pos
  have ha := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  have hc := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos))
  have eq : a*k ≡ m [MOD Q] := (moveFactorIff hq).mp newq
  have ne : a*k ≠ m := by
    intro h
    exact miss ⟨c*a*a,by rw [← step, ← h]; ring⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' lt.le).mp eq
    rw [Nat.mul_comm Q] at ht
    have he : a*k + t*Q = m := by omega
    have ht0 : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega, Nat.zero_mul] at he
      omega
    exact ⟨a*k,t,hc,Nat.mul_pos ha hk,ht0,by rw [he, ← step]; ring⟩
  · obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' gt.le).mp eq.symm
    rw [Nat.mul_comm Q] at ht
    have he : m + t*Q = a*k := by omega
    have ht0 : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega, Nat.zero_mul] at he
      omega
    exact ⟨m,t,hc,hm,ht0,by rw [he, ← step]; ring⟩

/-- A genuinely new hit at -p places a cubic bound on the divisor.
The bound holds for both signs of a*k - m. -/
theorem firstMoveBound (hk : 0 < k) (hq : Q ∣ p*k+1) (newq : Q ∣ p*m+a)
    (step : 4*c*a*m = p+Q) (miss : ¬ 4*k ∣ p+Q) :
    4*c*Q^2*(Q-1) < k^2*(p+Q)^2 := by
  obtain ⟨b,t,hc,hb,ht,eq⟩ := sortedMove hk hq newq step miss
  have dv : Q ∣ 4*c*b^2+1 := by
    have he : (4*c*b^2+1)+Q*(4*c*b*t) = (p*k+1)+Q*k := by
      calc
        _ = 4*c*b*(b+t*Q)+1 := by ring
        _ = _ := by rw [eq]; ring
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right Q (4*c*b*t))).mpr
    rw [he]
    exact Nat.dvd_add hq (Nat.dvd_mul_right Q k)
  have le := Nat.le_of_dvd (by omega : 0 < 4*c*b^2+1) dv
  have lt : Q < b+t*Q := by
    have h := Nat.mul_le_mul_right Q ht
    omega
  have sq : 4*c*b*Q < (p+Q)*k := by
    rw [← eq]
    exact Nat.mul_lt_mul_of_pos_left lt (by positivity)
  calc
    _ ≤ 4*c*Q^2*(4*c*b^2) := Nat.mul_le_mul_left _ (by omega)
    _ = (4*c*b*Q)^2 := by ring
    _ < ((p+Q)*k)^2 := Nat.pow_lt_pow_left sq (by decide)
    _ = _ := by ring

/-- If k is at most the square root of p, a divisor greater than p
cannot produce a genuinely new first hit by changing the labels. -/
theorem firstMoveSmall (hk : 0 < k) (hp : k^2 ≤ p) (hq : Q ∣ p*k+1)
    (newq : Q ∣ p*m+a) (step : 4*c*a*m = p+Q) (miss : ¬ 4*k ∣ p+Q) :
    Q ≤ p := by
  have ht := firstMoveBound hk hq newq step miss
  by_contra! large
  have hc : 1 ≤ c := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
    (Nat.pos_of_mul_pos_right (by omega : 0 < 4*c*a*m)))
  apply (not_le_of_gt ht)
  calc
    _ ≤ k^2*(2*Q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 4*Q^2*k^2 := by ring
    _ ≤ 4*c*Q^2*(Q-1) := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by omega)) (by omega)

/-- For a new hit at -1 the smaller label must be m. The two
positive gaps satisfy exact integer identities. -/
theorem secondMoveGaps (hk : k%4 = 3) (large : k < Q) (hq : Q ∣ p*k+1)
    (newq : Q ∣ p*m+a) (step : 4*c*a*m = 1+Q) (miss : ¬ 4*k ∣ 1+Q) :
    ∃ t r : ℕ, 0 < c ∧ 0 < a ∧ 0 < m ∧ 0 < t ∧ 3 ≤ r ∧ r%4 = 3 ∧
      a*k = m+t*Q ∧ k = 4*c*m*t+r ∧ m = a*r+t ∧ 4*c*m^2 = k+r*Q := by
  have pos : 0 < 4*c*a*m := by omega
  have hm := Nat.pos_of_mul_pos_left pos
  have ha := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  have hc := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos))
  have small : m < Q := by
    have h := Nat.mul_le_mul_right m (Nat.mul_le_mul_left (4*c) ha)
    rw [Nat.mul_one] at h
    have h' := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 4 hc)
    omega
  have eq := (moveFactorIff hq).mp newq
  rw [Nat.mod_eq_of_lt small] at eq
  obtain ⟨t,ht⟩ : ∃ t : ℕ, a*k = m+t*Q :=
    ⟨a*k/Q,by rw [← eq, Nat.mul_comm (a*k/Q), Nat.mod_add_div]⟩
  have ht0 : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, Nat.zero_mul, Nat.add_zero] at ht
    exact miss ⟨c*a*a,by rw [← step, ← ht]; ring⟩
  have he : 4*c*m^2 + (4*c*m*t)*Q = k+k*Q := by
    calc
      _ = 4*c*m*(m+t*Q) := by ring
      _ = 4*c*a*m*k := by rw [← ht]; ring
      _ = _ := by rw [step]; ring
  have hl : 4*c*m*t ≤ k := by
    by_contra! bad
    have aux := Nat.mul_le_mul_right Q bad
    rw [Nat.succ_mul] at aux
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  have h3 : r%4 = 3 := by
    rw [show 4*c*m*t = 4*(c*m*t) by ring] at hr
    omega
  have hs : m = a*r+t := by
    have h : a*k = (1+Q)*t+a*r := by rw [← step, hr]; ring
    rw [ht, Nat.add_mul, Nat.one_mul, Nat.mul_comm Q] at h
    omega
  rw [show k*Q = 4*c*m*t*Q+r*Q by rw [← Nat.add_mul, ← hr]] at he
  exact ⟨t,r,hc,ha,hm,ht0,by omega,h3,ht,hr,hs,by omega⟩

/-- At -1 and k = 3 mod 4 the complementary inequality improves
to a quadratic bound for every divisor greater than k. -/
theorem secondMoveBound (hk : k%4 = 3) (large : k < Q) (hq : Q ∣ p*k+1)
    (newq : Q ∣ p*m+a) (step : 4*c*a*m = 1+Q) (miss : ¬ 4*k ∣ 1+Q) :
    12*c*Q+4*c*k ≤ (k-3)^2 := by
  obtain ⟨t,r,_,_,_,ht,h3,_,_,hr,_,he⟩ := secondMoveGaps hk large hq newq step miss
  have hsmall : 4*c*m ≤ k-3 := by
    have aux := Nat.mul_le_mul_left (4*c*m) ht
    omega
  have hlow : k+3*Q ≤ 4*c*m^2 := by
    have aux := Nat.mul_le_mul_right Q h3
    omega
  calc
    _ = 4*c*(k+3*Q) := by ring
    _ ≤ 4*c*(4*c*m^2) := Nat.mul_le_mul_left _ hlow
    _ = (4*c*m)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hsmall 2

/-- Equality forces both gaps to be minimal. Conversely the single
equality m = 3*a+1 forces both minima. -/
theorem secondMoveEquality (hk : k%4 = 3) (large : k < Q) (hq : Q ∣ p*k+1)
    (newq : Q ∣ p*m+a) (step : 4*c*a*m = 1+Q) (miss : ¬ 4*k ∣ 1+Q) :
    12*c*Q+4*c*k = (k-3)^2 ↔ m = 3*a+1 := by
  obtain ⟨t,r,hc,ha,hm,ht,h3,_,_,hr,hs,he⟩ := secondMoveGaps hk large hq newq step miss
  have aux := Nat.mul_le_mul_left (4*c*m) ht
  have pos : 0 < 4*c*m := by positivity
  have lower : (4*c*m)^2 ≤ (k-3)^2 := Nat.pow_le_pow_left (by omega) 2
  constructor
  · intro h
    have r3 : r = 3 := by
      by_contra! ne
      have lt : k+3*Q < 4*c*m^2 := by
        rw [he]
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) _
      have contra : 12*c*Q+4*c*k < (4*c*m)^2 := by
        calc
          _ = 4*c*(k+3*Q) := by ring
          _ < 4*c*(4*c*m^2) := Nat.mul_lt_mul_of_pos_left lt (by omega)
          _ = _ := by ring
      omega
    have t1 : t = 1 := by
      by_contra! ne
      have lt : 4*c*m < k-3 := by
        have := Nat.mul_lt_mul_of_pos_left (show 1 < t by omega) pos
        omega
      have lt' := Nat.pow_lt_pow_left lt (show 2 ≠ 0 by decide)
      have s : (4*c*m)^2 = 12*c*Q+4*c*k := by
        rw [r3] at he
        calc
          _ = 4*c*(4*c*m^2) := by ring
          _ = _ := by rw [he]; ring
      omega
    rw [hs,r3,t1,Nat.mul_comm]
  intro h
  have bounds := Nat.mul_le_mul_left a h3
  rw [Nat.mul_comm a 3] at bounds
  have t1 : t = 1 := by omega
  have r3 : r = 3 := by
    by_contra! ne
    have := Nat.mul_lt_mul_of_pos_left (show 3 < r by omega) ha
    rw [Nat.mul_comm a 3] at this
    omega
  rw [t1, Nat.mul_one, r3] at hr
  rw [r3] at he
  rw [show k-3 = 4*c*m by omega]
  calc
    _ = 4*c*(k+3*Q) := by ring
    _ = _ := by rw [← he]; ring

/-- The gap parameters characterize every genuinely new second hit
with k below the given divisor. Their inequalities already exclude
a direct hit at the old index. -/
theorem secondMoveIff (hq : Q ∣ p*k+1) :
    (k%4 = 3 ∧ k < Q ∧ Q ∣ p*m+a ∧ 4*c*a*m = 1+Q ∧ ¬ 4*k ∣ 1+Q) ↔
    ∃ t r : ℕ, 0 < c ∧ 0 < t ∧ t < a ∧ r%4 = 3 ∧
      m = a*r+t ∧ k = 4*c*m*t+r ∧ 4*c*a*m = 1+Q := by
  constructor
  · rintro ⟨hk,large,newq,step,miss⟩
    obtain ⟨t,r,hc,_,_,ht,_,h4,_,hr,hs,_⟩ := secondMoveGaps hk large hq newq step miss
    refine ⟨t,r,hc,ht,?_,h4,hs,hr,step⟩
    by_contra! bad
    have aux := Nat.mul_le_mul_left (4*c*m) bad
    rw [show 4*c*m*a = 4*c*a*m by ring, step] at aux
    omega
  rintro ⟨t,r,hc,ht,ha,h4,hs,hr,step⟩
  have ar : 0 < a*r := Nat.mul_pos (by omega) (by omega)
  have lb : 4*m ≤ 4*c*m := Nat.mul_le_mul_right m (by omega)
  have eq : a*k = m+t*Q := by
    calc
      _ = a*r+(4*c*a*m)*t := by rw [hr]; ring
      _ = a*r+t+t*Q := by rw [step]; ring
      _ = _ := by rw [← hs]
  have hk : k%4 = 3 := by
    rw [show 4*c*m*t = 4*(c*m*t) by ring] at hr
    omega
  have large : k < Q := by
    have aux := Nat.mul_le_mul_left (4*c*m) (show t+1 ≤ a by omega)
    rw [Nat.mul_add, Nat.mul_one, show 4*c*m*a = 4*c*a*m by ring, step] at aux
    have aux' := Nat.mul_le_mul_right r (show 1 ≤ a by omega)
    omega
  refine ⟨hk,large,(moveFactorIff hq).mpr ?_,step,?_⟩
  · rw [eq, Nat.mul_comm t, Nat.add_mul_mod_self_left]
  intro hit
  have dv : k ∣ 1+Q := dvd_trans (Nat.dvd_mul_left k 4) hit
  have dv' : k ∣ a*r := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dv t)).mpr
    rw [show a*r+(1+Q)*t = a*k by rw [eq,hs]; ring]
    exact Nat.dvd_mul_left k a
  have aux := Nat.mul_le_mul_left (4*c*m) ht
  have := Nat.le_of_dvd ar dv'
  omega

/-- Every generated pair admits a residue class of inputs, since k
is automatically invertible modulo Q before an input is chosen. -/
theorem secondMoveCoprime {r : ℕ} (hs : m = a*r+t) (hr : k = 4*c*m*t+r)
    (step : 4*c*a*m = 1+Q) : Nat.Coprime k Q := by
  have eq : a*k = m+t*Q := by
    calc
      _ = a*r+(4*c*a*m)*t := by rw [hr]; ring
      _ = a*r+t+t*Q := by rw [step]; ring
      _ = _ := by rw [← hs]
  have hq := Nat.gcd_dvd_right k Q
  have hk := Nat.gcd_dvd_left k Q
  have hm : Nat.gcd k Q ∣ m := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hq t)).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_right hk a
  have h1 : Nat.gcd k Q ∣ 1 := by
    apply (Nat.dvd_add_iff_left hq).mpr
    rw [← step]
    exact dvd_mul_of_dvd_right hm _
  exact Nat.eq_one_of_dvd_one h1

end OffDiagonal

end ErdosStraus.RatioExchange
