import UniversalGlue
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Five sufficient tests attached to one factorization

The two smaller factors give a bound on their product. A successful
divisibility test yields two more denominators at the chosen first one.
The lemmas do not assume the existence of a successful test.
-/

namespace ErdosStraus.FiveTransfers

open ErdosStraus.Universal

variable {p X H a b c d r s f m : ℕ}

/-- First pattern with an arbitrary positive input. -/
theorem firstPattern (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (step : 4*X = p+H) (fac : X = c*a*b) (hit : H ∣ p*a+b) :
    ∃ y z, Decomposition p X y z := by
  obtain ⟨D, eq⟩ := hit
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at eq
    omega
  have hx : 0 < X := by rw [fac]; positivity
  refine ⟨c*D*b, p*c*a*D, hx, by positivity, by positivity, ?_⟩
  calc
    _ = (4*X)*(p*c^2*a*b*D^2) := by ring
    _ = (p*c^2*a*b*D)*(p*D + H*D) := by rw [step]; ring
    _ = _ := by rw [← eq, fac]; ring

/-- Second pattern with an arbitrary positive input. -/
theorem secondPattern (hp : 0 < p) (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (step : 4*X = p+H) (fac : X = c*a*d) (hit : H ∣ a+d) :
    ∃ y z, Decomposition p X y z := by
  obtain ⟨k, eq⟩ := hit
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at eq
    omega
  have hx : 0 < X := by rw [fac]; positivity
  refine ⟨p*c*a*k, p*c*d*k, hx, by positivity, by positivity, ?_⟩
  calc
    _ = (4*X)*(p^2*c^2*a*d*k^2) := by ring
    _ = (p^2*c^2*a*d*k)*(p*k + H*k) := by rw [step]; ring
    _ = _ := by rw [← eq, fac]; ring

/-- Five tests using just the prime, the shift and the selected pair. -/
def Hits (p H r s : ℕ) : Prop :=
  H ∣ 4*(r*s)*r+1 ∨ H ∣ p^2+4*(r*s)*r ∨ H ∣ p*r+s ∨
  H ∣ r+s ∨ H ∣ p+4*(r*s)*r

/-- All five tests recover the same first denominator. -/
theorem ofHits (hp : p.Prime) (hr : 0 < r) (hs : 0 < s) (hf : 0 < f)
    (hH : 0 < H) (small : H < p) (step : 4*X = p+H) (fac : X = r*s*f)
    (hit : Hits p H r s) : ∃ y z, Decomposition p X y z := by
  have unit : H.Coprime (4*(r*s)) := by
    have all : H.Coprime (4*X) := by
      rw [step, Nat.coprime_add_self_right]
      exact (hp.coprime_iff_not_dvd.mpr fun hd => small.not_ge (Nat.le_of_dvd hH hd)).symm
    exact all.of_dvd_right ⟨f, by rw [fac]; ring⟩
  rcases hit with h | h | h | h | h
  · apply firstPattern hp.pos hr hf hs step (by rw [fac]; ring)
    have both : H ∣ p*r+f+H*r := by
      have eq : p*r+f+H*r = f*(4*(r*s)*r+1) := by
        calc
          _ = (p+H)*r+f := by ring
          _ = _ := by rw [← step, fac]; ring
      rw [eq]
      exact dvd_mul_of_dvd_right h _
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right H r)).mpr both
  · apply firstPattern hp.pos hf hr hs step (by rw [fac]; ring)
    apply unit.dvd_of_dvd_mul_left
    have eq : 4*(r*s)*(p*f+r) = p*H+(p^2+4*(r*s)*r) := by
      calc
        _ = p*(4*X)+4*(r*s)*r := by rw [fac]; ring
        _ = _ := by rw [step]; ring
    rw [eq]
    exact Nat.dvd_add (Nat.dvd_mul_left H p) h
  · exact firstPattern hp.pos hr hs hf step (by rw [fac]; ring) h
  · exact secondPattern hp.pos hr hs hf step (by rw [fac]; ring) h
  · apply secondPattern hp.pos hr hf hs step (by rw [fac]; ring)
    apply unit.dvd_of_dvd_mul_left
    have eq : 4*(r*s)*(r+f) = H+(p+4*(r*s)*r) := by
      calc
        _ = 4*X+4*(r*s)*r := by rw [fac]; ring
        _ = _ := by rw [step]; ring
    rw [eq]
    exact Nat.dvd_add (dvd_refl _) h

/-- Product of the smaller two factors, including ties. -/
theorem smallPair (hr : r ≤ f) (hs : s ≤ f) (pair : m = r*s)
    (fac : X = m*f) : m^3 ≤ X^2 := by
  have hu : m ≤ f*f := by rw [pair]; exact Nat.mul_le_mul hr hs
  calc
    _ = m^2*m := by ring
    _ ≤ m^2*(f*f) := Nat.mul_le_mul_left _ hu
    _ = _ := by rw [fac]; ring

end ErdosStraus.FiveTransfers
