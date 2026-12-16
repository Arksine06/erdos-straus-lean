import FiniteFractionCount
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Uniform power bounds for representations by three unit fractions

The bound is stated using positive integer powers. All constants depend
only on the chosen exponent. This avoids real powers and asymptotic
notation in the statement and the proof.
-/

namespace ErdosStraus.FractionPowerBound

open Finset

variable {k m n : ℕ}

/-- For each small prime its entire loss is bounded independently
of the valuation. Group the exponent into blocks of size k. -/
theorem smallPrime (hk : 0 < k) {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v+1)^k ≤ k^k*p^v := by
  have hi : v+1 ≤ k*(v/k+1) := by
    have h := Nat.mod_add_div v k
    have h' := Nat.mod_lt v hk
    rw [mul_add,mul_one]
    omega
  have hb : v/k+1 ≤ 2^(v/k) := Nat.lt_two_pow_self
  calc
    _ ≤ (k*2^(v/k))^k := Nat.pow_le_pow_left (hi.trans (Nat.mul_le_mul_left _ hb)) _
    _ = k^k*2^(v/k*k) := by rw [mul_pow,pow_mul]
    _ ≤ k^k*p^(v/k*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _))

theorem primePower (hk : 0 < k) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    (v+1)^k ≤ (if p < 2^k then k^k else 1)*p^v := by
  split
  · exact smallPrime hk hp.two_le v
  · next h =>
    rw [one_mul]
    calc
      _ ≤ (2^v)^k := Nat.pow_le_pow_left (show v+1 ≤ 2^v from Nat.lt_two_pow_self) _
      _ = (2^k)^v := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _

def loss (k : ℕ) := (k^k)^(2^k)

theorem lossPos (k : ℕ) : 0 < loss k := by
  cases k with
  | zero => simp [loss]
  | succ k => unfold loss; positivity

/-- An explicit uniform version of the divisor estimate. -/
theorem divisorPower (hk : 0 < k) (n : ℕ) : n.divisors.card^k ≤ loss k*n := by
  by_cases he : n = 0
  · simp [he,zero_pow hk.ne']
  have small : (n.primeFactors.filter (fun p => p < 2^k)).card ≤ 2^k := by
    have sub : n.primeFactors.filter (fun p => p < 2^k) ⊆ range (2^k) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card sub
  rw [Nat.card_divisors he,← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < 2^k then k^k else 1)*p^n.factorization p) := by
      apply prod_le_prod'
      exact fun p hp => primePower hk (Nat.mem_primeFactors.mp hp).1 _
    _ = (k^k)^(n.primeFactors.filter (fun p => p < 2^k)).card*n := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization he,
        ← prod_filter,prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) small)


open ErdosStraus.FiniteFractionCount

theorem limitBound (hn : 0 < n) : limit n ≤ (4*128^6)*n^12 := by
  have h : scale n ≤ 128*n^2 := by
    unfold scale
    calc
      _ ≤ 32*(2*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  calc
    limit n ≤ 4*(128*n^2)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by ring

def uniformLoss (k : ℕ) := loss (144*k)*(4*128^6)

theorem uniformLossPos (k : ℕ) : 0 < uniformLoss k :=
  Nat.mul_pos (lossPos _) (by positivity)

theorem tauPower (hk : 0 < k) (hn : 0 < n) :
    (tau n)^(12*k) ≤ uniformLoss k*n := by
  obtain ⟨t,ht,eq⟩ := exists_mem_eq_sup (range (limit n+1))
    (by simp) (fun i : ℕ => i.divisors.card)
  have hi := (Nat.le_of_lt_succ (mem_range.mp ht)).trans (limitBound hn)
  have eq' : tau n = t.divisors.card := eq
  apply (Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0)).mp
  calc
    _ = t.divisors.card^(144*k) := by rw [eq',← pow_mul,show 12*k*12 = 144*k by ring]
    _ ≤ loss (144*k)*t := divisorPower (by positivity) t
    _ ≤ loss (144*k)*(4*128^6*n^12) := Nat.mul_le_mul_left _ hi
    _ = uniformLoss k*n^12 := by rw [uniformLoss]; ac_rfl
    _ ≤ (uniformLoss k)^12*n^12 := by
      apply Nat.mul_le_mul_right
      have bound := Nat.pow_le_pow_right (uniformLossPos k) (by decide : 1 ≤ 12)
      rwa [pow_one] at bound
    _ = _ := by rw [mul_pow]

theorem levelSquare (h : m ≤ 3*n) : (level m n)^2*m ≤ 8*n := by
  let b := Nat.sqrt (n/m)
  have e : b*b ≤ n/m := Nat.sqrt_le _
  have hi : m*(b*b) ≤ n := (Nat.mul_le_mul_left m e).trans (Nat.mul_div_le n m)
  have small : (b+1)^2 ≤ 2*(b*b+1) := by
    cases b with
    | zero => decide
    | succ b => linarith only [Nat.zero_le (b*b)]
  calc
    _ ≤ 2*(b*b+1)*m := Nat.mul_le_mul_right _ small
    _ ≤ _ := by linarith only [hi,h]

/-- The count uses positive denominators in nondecreasing order. -/
noncomputable def F (m n : ℕ) := {x | Represents m n x}.ncard

theorem countRational (hm : 0 < m) (hn : 0 < n) :
    F m n = {x : Denoms | 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
      (m : ℚ)/n = 1/x.1+1/x.2.1+1/x.2.2}.ncard := by
  unfold F
  apply congrArg Set.ncard
  ext x
  change ErdosStraus.RelativeGCD.Triple m n x.1 x.2.1 x.2.2 ↔ _
  constructor
  · intro h
    exact ⟨h.px,h.xy,h.yz,(ErdosStraus.RelativeGCD.tripleIff hm hn h.px h.xy h.yz).mp h⟩
  · rintro ⟨hx,xy,yz,eq⟩
    exact (ErdosStraus.RelativeGCD.tripleIff hm hn hx xy yz).mpr eq

def constant (k : ℕ) := 40^(2*k)*8^k*uniformLoss k

/-- For each positive integer k the constant is independent of both
m and n. Taking the 2k-th root gives exponent 1/(2k) beyond the
square-root scale. -/
theorem powerCount (hk : 0 < k) (m : ℕ) (hn : 0 < n) :
    F m n^(2*k)*m^k ≤ constant k*n^(k+1) := by
  by_cases h : m ≤ 3*n
  · have first : F m n ≤ 40*level m n*tau n^6 := count m n
    calc
      _ ≤ (40*level m n*tau n^6)^(2*k)*m^k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left first _)
      _ = 40^(2*k)*((level m n)^2*m)^k*(tau n)^(12*k) := by
        rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul]
        rw [show 6*(2*k) = 12*k by ring]
        ring
      _ ≤ 40^(2*k)*(8*n)^k*(uniformLoss k*n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (levelSquare h) _))
          (tauPower hk hn)
      _ = _ := by rw [constant,mul_pow,pow_succ]; ring
  · have empty : {x | Represents m n x} = ∅ := by
      ext x
      exact ⟨fun hx => False.elim (h (ErdosStraus.RelativeGCD.Triple.smallNumerator hx)),
        fun hx => False.elim hx⟩
    have zero : F m n = 0 := by simp [F,empty]
    rw [zero,zero_pow (by positivity : 2*k ≠ 0),zero_mul]
    exact Nat.zero_le _

theorem uniform (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      F m n^(2*k)*m^k ≤ C*n^(k+1) := by
  refine ⟨constant k,?_,fun m _ _ hn => powerCount hk m hn⟩
  unfold constant
  have := uniformLossPos k
  positivity


/-- The complete theorem in terms of rational numbers alone.
For each k the same C works for all positive inputs. Repeated
denominators are allowed and each ordered triple is counted once. -/
theorem rationalUniform (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      let S : Set (ℕ × ℕ × ℕ) :=
        {x | 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
          (m : ℚ)/n = 1/x.1+1/x.2.1+1/x.2.2}
      S.Finite ∧ S.ncard^(2*k)*m^k ≤ C*n^(k+1) := by
  obtain ⟨C,hc,bound⟩ := uniform k hk
  refine ⟨C,hc,?_⟩
  intro m n hm hn S
  have h := bound m n hm hn
  rw [countRational hm hn] at h
  refine ⟨(finiteRepresentations m n).subset ?_,h⟩
  rintro x ⟨px,xy,yz,eq⟩
  exact (ErdosStraus.RelativeGCD.tripleIff hm hn px xy yz).mpr eq

end ErdosStraus.FractionPowerBound
