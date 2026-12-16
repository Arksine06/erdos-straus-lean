import Arrival

/-! # Two-block transfer across the ordinary and inverse periods

The ordinary period is p - q and the inverse period is p*q - 1.
Divisibilities include a factor of four to avoid division in natural numbers.
The input row and the period hit are hypotheses throughout.
-/

namespace ErdosStraus.Reblock
open ErdosStraus.SourceLift ErdosStraus.Upstream ErdosStraus.Arrival

variable {p q c a d b s m u w : ℕ}

private theorem inverseFirst (hp : 0 < p) (hq : 0 < q)
    (src : u*w = q*s+1) (hit : u ∣ p*q-1) : u ∣ p+s := by
  obtain ⟨k,hk⟩ := hit
  have eq : p*q = u*k+1 := by have := Nat.mul_pos hp hq; omega
  have sum : p+s+u*(k*s) = u*(p*w) := by
    calc
      _ = (u*k+1)*s+p := by ring
      _ = p*(q*s+1) := by rw [← eq]; ring
      _ = _ := by rw [← src]; ring
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right u (k*s))).mpr ⟨_, sum⟩

private theorem inverseSecond (hp : 0 < p) (hq : 0 < q)
    (src : u*w = q+s) (hit : u ∣ p*q-1) : u ∣ p*s+1 := by
  obtain ⟨k,hk⟩ := hit
  have eq : p*q = u*k+1 := by have := Nat.mul_pos hp hq; omega
  have sum : p*s+1+u*k = u*(p*w) := by
    calc
      _ = (u*k+1)+p*s := by ring
      _ = p*(q+s) := by rw [← eq]; ring
      _ = _ := by rw [← src]; ring
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right u k)).mpr ⟨_, sum⟩

/-- Keeping c and a under the inverse period exchanges the two shifts.
The new row has shift L where s*L = 4*c*a^2 + 1. -/
theorem swapShifts (hp : 0 < p) (hq : 0 < q)
    (h : Row q c a d b s m) (src : 4*c*a*d = q*s+1)
    (hit : 4*c*a ∣ p*q-1) :
    ∃ B L z, p+s = 4*c*a*B ∧ 4*c*a^2+1 = s*L ∧ Row p c a z B L 1 := by
  have root : s ∣ 4*c*a^2+1 := by
    have eq : 4*c*a^2+1+q*s = s*(4*c*a*b) := by
      calc
        _ = 4*c*a*a+(q*s+1) := by ring
        _ = 4*c*a*(a+d) := by rw [← src]; ring
        _ = _ := by rw [h.sum]; ring
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left s q)).mpr ⟨_, eq⟩
  obtain ⟨B, hB⟩ := inverseFirst hp hq src hit
  obtain ⟨L,z,e,_,_,row⟩ := rowOfRoot hp h.hs h.hc h.ha root hB
  exact ⟨B,L,z,hB,e,row⟩

theorem orderedOfSwap (hp : p.Prime) (r : p % 4 = 1) (hq : 0 < q)
    (h : Row q c a d b s m) (src : 4*c*a*d = q*s+1)
    (hit : 4*c*a ∣ p*q-1) : OrderedTarget p := by
  obtain ⟨_,_,_,_,_,row⟩ := swapShifts hp.pos hq h src hit
  exact row.ordered hp r

/-- Keeping both endpoints works for either period. The inverse period
switches the two patterns. -/
theorem orderedOfEndpoints (hp : p.Prime) (r : p % 4 = 1) (hq : 0 < q)
    (le : q ≤ p) (h : Row q c a d b s m)
    (hit : 4*a*d ∣ p-q ∨ 4*a*d ∣ p*q-1) : OrderedTarget p := by
  have target : 4*a*d ∣ p*s+1 ∨ 4*a*d ∣ p+s := by
    have rearr : 4*a*d*c = 4*c*a*d := by ring
    rcases hit with ⟨k,hk⟩ | inv
    · have eq : p = q+4*a*d*k := by omega
      rcases h.bal with ⟨_,e⟩ | ⟨_,e⟩
      · left
        refine ⟨c+k*s, ?_⟩
        rw [Nat.mul_add, rearr, e, eq]
        ring
      · right
        refine ⟨c+k, ?_⟩
        rw [Nat.mul_add, rearr, e, eq]
        ring
    · rcases h.bal with ⟨_,e⟩ | ⟨_,e⟩
      · exact Or.inr (inverseFirst hp.pos hq (rearr.trans e) inv)
      · exact Or.inl (inverseSecond hp.pos hq (rearr.trans e) inv)
  rcases target with ⟨C,e⟩ | ⟨C,e⟩
  · have pos : 0 < C := Nat.pos_of_ne_zero (by intro z; rw [z,Nat.mul_zero] at e; omega)
    have row : Row p C a d b s 1 := ⟨pos,h.ha,h.hd,h.hb,h.hs,h.sum,
      Or.inl ⟨rfl, by rw [e]; ring⟩⟩
    exact row.ordered hp r
  · have pos : 0 < C := Nat.pos_of_ne_zero (by
      intro z; rw [z,Nat.mul_zero] at e; have := hp.pos; omega)
    have row : Row p C a d b s s := ⟨pos,h.ha,h.hd,h.hb,h.hs,h.sum,
      Or.inr ⟨rfl, by rw [e]; ring⟩⟩
    exact row.ordered hp r

private theorem pairOfMissing {l t : ℕ} (hl : l.Prime) (occ : l ∣ c*a*d)
    (hit : 4*c*a*d ∣ l*t) : 4*a*d ∣ t ∨ 4*c*d ∣ t ∨ 4*c*a ∣ t := by
  rcases hl.dvd_mul.mp occ with ca | ld
  · rcases hl.dvd_mul.mp ca with lc | la
    · left
      apply Nat.dvd_of_mul_dvd_mul_left hl.pos
      apply dvd_trans _ hit
      rw [show 4*c*a*d = c*(4*a*d) by ring]
      exact mul_dvd_mul lc (dvd_refl _)
    · right; left
      apply Nat.dvd_of_mul_dvd_mul_left hl.pos
      apply dvd_trans _ hit
      rw [show 4*c*a*d = a*(4*c*d) by ring]
      exact mul_dvd_mul la (dvd_refl _)
  · right; right
    apply Nat.dvd_of_mul_dvd_mul_left hl.pos
    apply dvd_trans _ hit
    rw [show 4*c*a*d = d*(4*c*a) by ring]
    exact mul_dvd_mul ld (dvd_refl _)

/-- If either period supplies the full first row up to one prime occurrence,
no prior choice of the block containing that occurrence is needed. -/
theorem orderedFirstMissingPrime {l : ℕ} (hp : p.Prime) (r : p % 4 = 1)
    (hq : 0 < q) (le : q ≤ p) (h : Row q c a d b s 1)
    (src : 4*c*a*d = q*s+1) (hl : l.Prime) (occ : l ∣ c*a*d)
    (hit : 4*c*a*d ∣ l*(p-q) ∨ 4*c*a*d ∣ l*(p*q-1)) : OrderedTarget p := by
  rcases hit with direct | inv
  · rcases pairOfMissing hl occ direct with ad | cd | ca
    · exact orderedOfEndpoints hp r hq le h (Or.inl ad)
    · exact orderedOfStep hp r h.swap le (by rw [Nat.mul_one]; exact cd)
    · exact orderedOfStep hp r h le (by rw [Nat.mul_one]; exact ca)
  · rcases pairOfMissing hl occ inv with ad | cd | ca
    · exact orderedOfEndpoints hp r hq le h (Or.inr ad)
    · exact orderedOfSwap hp r hq h.swap
        (by rw [show 4*c*d*a = 4*c*a*d by ring]; exact src) cd
    · exact orderedOfSwap hp r hq h src ca

end ErdosStraus.Reblock
