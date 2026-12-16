import BoundedShift
import FiveTransfers

/-!
# A bounded pair of factors and five tests for the ordered target

For a fixed shift below the prime, the tests are equivalent to completing
the corresponding first denominator. The chosen pair can always consist
of the smaller two members of a factorization. The statement of the test
needs only the shift and the pair, with no third factor quantified.
-/

namespace ErdosStraus.FiveEquivalence

open ErdosStraus.Universal ErdosStraus.Upstream ErdosStraus.SignedRatios
open ErdosStraus.BoundedShift ErdosStraus.FiveTransfers

variable {p H X a b k r s f : ℕ}

/-- A test at a prescribed shift. The bound is strict. -/
def PairAt (p H : ℕ) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 4*(r*s)^3 < p^2 ∧
    4*(r*s) ∣ p+H ∧ Hits p H r s

/-- The statement evaluated separately at each prime. -/
def BoundedPair (p : ℕ) : Prop :=
  ∃ H : ℕ, 0 < H ∧ H < p ∧ PairAt p H

/-- The missing factor controls the size of the selected product. -/
theorem packPair (small : H < p) (step : 4*X = p+H) (fac : X = r*s*f)
    (rf : r ≤ f) (sf : s ≤ f) (test : Hits p H r s) :
    PairAt p H := by
  have hx : 0 < X := by omega
  have prod : 0 < r*s*f := by rw [← fac]; exact hx
  have hp : 0 < p := by omega
  have hg : 0 < r*s := Nat.pos_of_mul_pos_right prod
  have lt : 2*X < p := by omega
  refine ⟨r, s, Nat.pos_of_mul_pos_right hg, Nat.pos_of_mul_pos_left hg, ?_,
    ⟨f, by rw [← step, fac]; ring⟩, test⟩
  calc
    _ ≤ 4*X^2 := Nat.mul_le_mul_left 4 (smallPair rf sf rfl fac)
    _ = (2*X)*(2*X) := by ring
    _ < p*(2*X) := Nat.mul_lt_mul_of_pos_right lt (by omega)
    _ < p^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left lt hp

/-- Convert the quadratic test before permuting the factors. -/
theorem scaledTest (step : 4*X = p+H) (fac : X = a*b*k)
    (test : H ∣ 4*a^2*k+1) : H ∣ p*a+b := by
  have eq : p*a+b+H*a = b*(4*a^2*k+1) := by
    calc
      _ = (p+H)*a+b := by ring
      _ = _ := by rw [← step, fac]; ring
  rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right H a), eq]
  exact dvd_mul_of_dvd_right test _

/-- Omit a largest factor in the quadratic pattern. -/
theorem quadraticPair (small : H < p) (step : 4*X = p+H) (fac : X = a*b*k)
    (test : H ∣ 4*a^2*k+1) : PairAt p H := by
  have scaled := scaledTest step fac test
  by_cases omitB : a ≤ b ∧ k ≤ b
  · refine packPair small step (by rw [fac]; ring : X = a*k*b)
      omitB.1 omitB.2 (Or.inl ?_)
    rwa [show 4*(a*k)*a+1 = 4*a^2*k+1 by ring]
  by_cases omitA : b ≤ a ∧ k ≤ a
  · refine packPair small step (by rw [fac]; ring : X = b*k*a)
      omitA.1 omitA.2 (Or.inr (Or.inl ?_))
    have eq : p^2+4*(b*k)*b+p*H = 4*(b*k)*(p*a+b) := by
      calc
        _ = p*(p+H)+4*(b*k)*b := by ring
        _ = _ := by rw [← step, fac]; ring
    rw [Nat.dvd_add_iff_left (Nat.dvd_mul_left H p), eq]
    exact dvd_mul_of_dvd_right scaled _
  exact packPair small step fac (by omega) (by omega) (Or.inr (Or.inr (Or.inl scaled)))

/-- Leave out one of the summands in the additive pattern. -/
theorem omitSummand (small : H < p) (step : 4*X = p+H) (fac : X = a*b*k)
    (ab : a ≤ b) (kb : k ≤ b) (test : H ∣ a+b) : PairAt p H := by
  refine packPair small step (by rw [fac]; ring : X = a*k*b) ab kb
    (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
  have eq : p+4*(a*k)*a+H = 4*(a*k)*(a+b) := by
    calc
      _ = (p+H)+4*(a*k)*a := by ring
      _ = _ := by rw [← step, fac]; ring
  rw [Nat.dvd_add_iff_left (dvd_refl H), eq]
  exact dvd_mul_of_dvd_right test _

/-- Omit a largest factor in the additive pattern. -/
theorem additivePair (small : H < p) (step : 4*X = p+H) (fac : X = a*b*k)
    (test : H ∣ a+b) : PairAt p H := by
  by_cases omitB : a ≤ b ∧ k ≤ b
  · exact omitSummand small step fac omitB.1 omitB.2 test
  by_cases omitA : b ≤ a ∧ k ≤ a
  · exact omitSummand small step (by rw [fac]; ring : X = b*a*k)
      omitA.1 omitA.2 (by rwa [add_comm])
  exact packPair small step fac (by omega) (by omega)
    (Or.inr (Or.inr (Or.inr (Or.inl test))))

/-- On a single row the five bounded tests capture exactly the possible
completions of the prescribed denominator. -/
theorem completionIffPairAt (hp : p.Prime) (mod4 : p % 4 = 1)
    (pos : 0 < H) (small : H < p) (step : 4*X = p+H) :
    (∃ y z, Decomposition p X y z) ↔ PairAt p H := by
  constructor
  · intro done
    have : NeZero H := ⟨pos.ne'⟩
    have unit := shiftUnit hp mod4 step small
    have hit : Hit H (p*X) := by
      rw [← oddRatiosIffHit H (p*X) 0, oddRatiosIffCompletion hp.pos step unit]
      exact done
    obtain ⟨a,b,k,fac, test | test⟩ :=
      (hitIffSplit hp step (Nat.coprime_mul_iff_right.mp unit).2).mp hit
    · exact additivePair small step fac test
    · exact quadraticPair small step fac test
  · rintro ⟨r,s,hr,hs,_,⟨f,eq⟩,test⟩
    have fac : X = r*s*f := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      rw [step, eq]
      ring
    have prod : 0 < r*s*f := by rw [← fac]; omega
    exact ofHits hp hr hs (Nat.pos_of_mul_pos_left prod) pos small step fac test

/-- Pointwise equivalence to the ordered rational statement at a prime. -/
theorem orderedIffBoundedPair (hp : p.Prime) (mod4 : p % 4 = 1) :
    OrderedTarget p ↔ BoundedPair p := by
  constructor
  · intro ordered
    obtain ⟨X,H,pos,small,step,hit⟩ := (orderedIffHit hp mod4).mp ordered
    exact ⟨H,pos,small,(completionIffPairAt hp mod4 pos small step).mp
      (fromHit hp.pos step dvd_rfl hit)⟩
  · rintro ⟨H,pos,small,pair⟩
    obtain ⟨r,s,hr,hs,bound,⟨f,eq⟩,test⟩ := pair
    have step : 4*(r*s*f) = p+H := by rw [eq]; ring
    obtain ⟨y,z,dec⟩ := (completionIffPairAt hp mod4 pos small step).mpr
      ⟨r,s,hr,hs,bound,⟨f,eq⟩,test⟩
    exact (strictIffOrderedTarget hp.pos).mp
      (ErdosStraus.Order.strictOfPrimeDivisors mod4 hp.eq_one_or_self_of_dvd dec)

/-- Equivalence to the full target. Neither side is assumed proved. -/
theorem upstreamIffBoundedPair :
    (∀ n : ℕ, 2 < n → OrderedTarget n) ↔
    (∀ p : ℕ, p.Prime → p % 4 = 1 → BoundedPair p) := by
  rw [upstreamIffHits]
  constructor
  · intro hits p hp mod4
    exact (orderedIffBoundedPair hp mod4).mp ((orderedIffHit hp mod4).mpr (hits p hp mod4))
  · intro pairs p hp mod4
    exact (orderedIffHit hp mod4).mp ((orderedIffBoundedPair hp mod4).mpr (pairs p hp mod4))

end ErdosStraus.FiveEquivalence
