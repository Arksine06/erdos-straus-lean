import NormGluing
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-! # Complementary divisors of the full norm

A divisor is called a hit here when adding the numerator gives a multiple of
the modulus. Its complementary divisor is then also a hit. The proof uses the
full integer `p^2 + m*c`, with no chosen factor removed from it.
-/

namespace ErdosStraus.Norm
open ErdosStraus.Universal

/-- Restoring a removed factor H lets each divisor of H adjust the target for
the factors of N. The characterization remains exact when H and N overlap. -/
theorem fullHitIffAdjusted {p m H N : ℕ} :
    (∃ Q, Q ∣ H*N ∧ m ∣ Q+p) ↔
      ∃ e q, e ∣ H ∧ q ∣ N ∧ m ∣ e*q+p := by
  constructor
  · rintro ⟨Q, hQ, ht⟩
    obtain ⟨e, q, he, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hQ
    exact ⟨e, q, he, hq, ht⟩
  · rintro ⟨e, q, he, hq, ht⟩
    exact ⟨e*q, Nat.mul_dvd_mul he hq, ht⟩

/-- A single hit on the full norm forces its complementary divisor to hit. -/
theorem complementaryHit {p m c Q R : ℕ} (unit : m.Coprime p)
    (factor : Q * R = p^2 + m*c) (hit : m ∣ Q + p) : m ∣ R + p := by
  apply unit.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right m c)).mpr
  have product : p * (R + p) + m * c = (Q + p) * R := by
    calc
      _ = (p^2 + m*c) + p*R := by ring
      _ = _ := by rw [← factor]; ring
  rw [product]
  exact hit.trans (Nat.dvd_mul_right _ _)

/-- The norm factorization and the positive lattice equation are equivalent
once both divisors are written in the target residue class. -/
theorem factorIffLattice {p m c Q R K M : ℕ} (hm : 0 < m)
    (first : m*K = Q+p) (second : m*M = R+p) :
    Q*R = p^2 + m*c ↔ m*K*M = p*(K+M) + c := by
  have expansion : m*(m*K*M) + p^2 =
      Q*R + m*(p*(K+M)) := by
    calc
      _ = (m*K)*(m*M) + p^2 := by ring
      _ = Q*R + p*((Q+p)+(R+p)) := by rw [first, second]; ring
      _ = _ := by rw [← first, ← second]; ring
  constructor
  · intro hf
    apply Nat.eq_of_mul_eq_mul_left hm
    apply Nat.add_right_cancel (m := p^2)
    rw [expansion, hf]
    ring
  · intro he
    rw [he, Nat.mul_add] at expansion
    calc
      Q*R = p^2 + m*c := by omega

/-- A hit produces positive quotient coordinates, with the full norm supplying
the second congruence. The quotient coordinates are exchanged by complementation. -/
theorem coordinatesFromHit {p m c Q R : ℕ} (hp : 0 < p) (hm : 0 < m)
    (unit : m.Coprime p) (factor : Q*R = p^2 + m*c) (hit : m ∣ Q+p) :
    ∃ K M, 0 < K ∧ 0 < M ∧ m*K = Q+p ∧ m*M = R+p ∧
      m*K*M = p*(K+M)+c := by
  obtain ⟨K, hK⟩ := hit
  obtain ⟨M, hM⟩ := complementaryHit unit factor ⟨K, hK⟩
  have kp : 0 < K := Nat.pos_of_mul_pos_left (show 0 < m*K by omega)
  have mp : 0 < M := Nat.pos_of_mul_pos_left (show 0 < m*M by omega)
  exact ⟨K, M, kp, mp, hK.symm, hM.symm, (factorIffLattice hm hK.symm hM.symm).mp factor⟩

/-- Every positive lattice point supplies an actual pair of positive divisors
of the full norm, without a primality or coprimality hypothesis. -/
theorem hitFromCoordinates {p m c K M : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hk : 0 < K) (hs : 0 < M) (eqn : m*K*M = p*(K+M)+c) :
    ∃ Q R, 0 < Q ∧ 0 < R ∧ m*K = Q+p ∧ m*M = R+p ∧ Q*R = p^2 + m*c := by
  have upper {a b : ℕ} (ha : 0 < a) (he : m*a*b = p*(a+b)+c) : p < m*a := by
    by_contra! h
    have bound := Nat.mul_le_mul_right b h
    have extra := Nat.mul_pos hp ha
    rw [Nat.mul_add] at he
    omega
  have hK := upper hk eqn
  have hM := upper hs (show m*M*K = p*(M+K)+c by
    calc
      _ = m*K*M := by ring
      _ = _ := by rw [eqn, Nat.add_comm K M])
  have hq := (Nat.sub_add_cancel (Nat.le_of_lt hK)).symm
  have hr := (Nat.sub_add_cancel (Nat.le_of_lt hM)).symm
  exact ⟨m*K-p, m*M-p, by omega, by omega, hq, hr,
    (factorIffLattice hm hq hr).mpr eqn⟩

/-- The exact divisibility needed for the third denominator is on the product
of the two coordinates. In particular, no individual divisibility of d is needed. -/
theorem fromLatticeDivisibility {p d c K M : ℕ} (hp : 0 < p) (hd : 0 < d)
    (hk : 0 < K) (hm : 0 < M) (lattice : (4*d)*K*M = p*(K+M)+c)
    (integral : c ∣ p*d*K*M) :
    Decomposition p (d*K) (d*M) ((p*d*K*M)/c) := by
  let T := (p*d*K*M)/c
  have ht : c*T = p*d*K*M := Nat.mul_div_cancel' integral
  have hprod := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hd) hk) hm
  have hT := Nat.pos_of_mul_pos_left (show 0 < c*T by rwa [ht])
  refine ⟨Nat.mul_pos hd hk, Nat.mul_pos hd hm, hT, ?_⟩
  change 4*(d*K)*(d*M)*T = p*((d*K)*(d*M)+(d*K)*T+(d*M)*T)
  calc
    _ = d*T*((4*d)*K*M) := by ring
    _ = d*T*(p*(K+M)+c) := by rw [lattice]
    _ = d*T*(p*(K+M)) + d*(c*T) := by ring
    _ = _ := by rw [ht]; ring

/-- For a parameter coprime to the numerator, the divisibility of the third
denominator can be tested on either one of the two coordinates alone. -/
theorem oneCoordinateIff {p d c Q R K M : ℕ} (hd : 0 < d) (unit : c.Coprime p)
    (factor : Q*R = p^2+(4*d)*c) (first : (4*d)*K = Q+p) (second : (4*d)*M = R+p) :
    c ∣ p*d*K*M ↔ c ∣ d*K^2 := by
  have lattice := (factorIffLattice (by omega : 0 < 4*d) first second).mp factor
  have hpair : p*M+c = R*K := by
    have e : R*K+p*K = p*K+(p*M+c) := by
      calc
        _ = (R+p)*K := by ring
        _ = (4*d)*K*M := by rw [← second]; ring
        _ = _ := by rw [lattice]; ring
    omega
  have scaled : p*d*K*M + c*(d*K) = R*(d*K^2) := by
    calc
      _ = (p*M+c)*(d*K) := by ring
      _ = _ := by rw [hpair]; ring
  have unitF : c.Coprime (p^2+(4*d)*c) :=
    (Nat.coprime_add_mul_right_right c (p^2) (4*d)).mpr (unit.pow_right 2)
  have unitR := Nat.Coprime.of_dvd_right (Nat.dvd_mul_left R Q) (factor ▸ unitF)
  rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right c (d*K)), scaled]
  exact ⟨unitR.dvd_of_dvd_mul_left, fun h => h.trans (Nat.dvd_mul_left _ _)⟩

/-- This condition uses just the chosen divisor Q to check the budget.
No factorization of the complementary coordinate is required. -/
theorem fromSingleDivisorBudget {p d c Q : ℕ} (hp : 0 < p) (hd : 0 < d)
    (unit : (4*d).Coprime p) (uc : c.Coprime p) (factor : Q ∣ p^2 + (4*d)*c)
    (hit : 4*d ∣ Q+p) (budget : c ∣ d*((Q+p)/(4*d))^2) :
    ∃ x y z, Decomposition p x y z := by
  obtain ⟨R, hR⟩ := factor
  have modpos : 0 < 4*d := by omega
  obtain ⟨K, M, hk, hm, hK, hM, he⟩ := coordinatesFromHit hp modpos unit hR.symm hit
  have quo : (Q+p)/(4*d) = K := by rw [← hK, Nat.mul_div_cancel_left _ modpos]
  rw [quo] at budget
  exact ⟨_, _, _, fromLatticeDivisibility hp hd hk hm he
    ((oneCoordinateIff hd uc hR.symm hK hM).mpr budget)⟩

/-- For a square parameter, the single-coordinate budget is itself a
divisibility condition on the coordinate. Write d = r*s^2 with r squarefree. -/
theorem squareBudgetIff {r s b K : ℕ} (hr : Squarefree r) (hs : 0 < s)
    (hb : 0 < b) (hk : 0 < K) :
    b^2 ∣ (r*s^2)*K^2 ↔ b / Nat.gcd b s ∣ K := by
  have nonzero : s*K ≠ 0 := (Nat.mul_pos hs hk).ne'
  have remove : b^2 ∣ r*(s*K)^2 ↔ b ∣ s*K := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hb.ne')
        (mul_ne_zero hr.ne_zero (pow_ne_zero 2 nonzero)),
      ← Nat.factorization_le_iff_dvd hb.ne' nonzero,
      Nat.factorization_mul hr.ne_zero (pow_ne_zero 2 nonzero),
      Nat.factorization_pow, Nat.factorization_pow]
    constructor <;> intro h q
    · have hq := h q
      have hrq := hr.natFactorization_le_one q
      simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hq
      omega
    · have hq := h q
      simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
      omega
  rw [show (r*s^2)*K^2 = r*(s*K)^2 by ring, remove,
    Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left b s) (Nat.gcd_pos_of_pos_left s hb)]
  simpa only [Nat.mul_comm K (Nat.gcd b s)] using
    (Nat.dvd_gcd_mul_iff_dvd_mul (k := b) (n := s) (m := K)).symm

/-- The previous normalized norm may be replaced by the full norm. If c
divides d, every target divisor gives three positive denominators. -/
theorem fromFullNormHit {p d c Q R : ℕ} (hp : 0 < p) (hd : 0 < d)
    (unit : (4*d).Coprime p) (factor : Q*R = p^2 + (4*d)*c)
    (hit : 4*d ∣ Q+p) (budget : c ∣ d) :
    ∃ x y z, Decomposition p x y z := by
  obtain ⟨K, M, hk, hm, _, _, he⟩ :=
    coordinatesFromHit hp (by omega : 0 < 4*d) unit factor hit
  have div : d ∣ p*d*K*M := ⟨p*K*M, by ring⟩
  exact ⟨_, _, _, fromLatticeDivisibility hp hd hk hm he (budget.trans div)⟩

private theorem primeByTable {n limit : ℕ} (two : 2 ≤ n) (bound : n < limit*limit)
    (trial : ∀ a : Fin limit, 2 ≤ a.val → ¬a.val ∣ n) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨two, fun a ha hle => ?_⟩
  exact trial ⟨a, lt_of_le_of_lt hle (Nat.sqrt_lt.mpr bound)⟩ ha

set_option maxRecDepth 4096 in
/-- At the same prime, every divisor of the normalized norm misses but 375
hits on the full norm and gives the displayed positive denominators. -/
theorem fullNormStrictGain :
    Nat.Prime 41161 ∧ 41161 % 840 = 1 ∧
    (∀ q : ℕ, q ∣ 188247625 → ¬704 ∣ q+41161) ∧
    (9*188247625 = 41161^2+704*1) ∧ 375 ∣ 9*188247625 ∧ 704 ∣ 375+41161 ∧
    Decomposition 41161 10384 1139776 2767944876224 := by
  have prime : Nat.Prime 41161 := primeByTable (limit := 204) (by decide) (by decide) (by decide)
  refine ⟨prime, by decide, ?_, by decide, by decide, by decide, by unfold Decomposition; decide⟩
  intro q hq
  obtain ⟨a, z, ha, hz, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show q ∣ 125*(71*21211) from hq)
  obtain ⟨b, c, hb, hc, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hz
  have table : ∀ i : Fin 126, i.val ∣ 125 →
      i.val = 1 ∨ i.val = 5 ∨ i.val = 25 ∨ i.val = 125 := by decide
  have hvals := table ⟨a, by have := Nat.le_of_dvd (by decide : 0 < 125) ha; omega⟩ ha
  have bvals := (Nat.dvd_prime (by decide : Nat.Prime 71)).mp hb
  have primeC : Nat.Prime 21211 := primeByTable (limit := 147) (by decide) (by decide) (by decide)
  have cvals := (Nat.dvd_prime primeC).mp hc
  rcases hvals with rfl | rfl | rfl | rfl <;>
    rcases bvals with rfl | rfl <;> rcases cvals with rfl | rfl <;> decide

end ErdosStraus.Norm
