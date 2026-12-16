import UpstreamTarget
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# Moving the first denominator while retaining an actual factor

An old denominator W₀ = TR is replaced by W₀+r.  One factor A comes
from T and the other factor B comes from p-S.  The hypotheses use
S dividing a square instead of introducing a separate square-root
divisibility function.  No primality or size restriction is imposed
on the retained factor R.
-/

namespace ErdosStraus.ShiftedCarry

open ErdosStraus.Universal ErdosStraus.Upstream

variable {p S W₀ W r q d N y A B T R L : ℕ}

/-- With W² = dN and qy = pW+d, cancellation of d modulo q gives the
last denominator. This also recovers the auxiliary congruence 4N = -1. -/
theorem squareWitness (hp : 0 < p) (hq : 0 < q) (cop : q.Coprime p)
    (row : 4*W = p+q) (square : W^2 = d*N) (carry : q*y = p*W+d) :
    q ∣ 4*N+1 ∧ q ∣ W+p*N ∧ Decomposition p W y (p*((W+p*N)/q)) := by
  have hw : 0 < W := by omega
  have hy : 0 < y := Nat.pos_of_mul_pos_left
    (show 0 < q*y by have := Nat.mul_pos hp hw; omega)
  have unit : q.Coprime (4*W) := by rw [row,Nat.coprime_add_self_right]; exact cop
  have cd : q.Coprime d := by
    have cw : q.Coprime W := unit.of_dvd_right (Nat.dvd_mul_left _ _)
    exact (cw.pow_right 2).of_dvd_right ⟨N,square⟩
  have eq : d*(W+p*N) = q*(W*y) := by
    calc
      _ = W*d+p*(d*N) := by ring
      _ = W*(p*W+d) := by rw [← square]; ring
      _ = _ := by rw [← carry]; ring
  have div : q ∣ W+p*N := cd.dvd_of_dvd_mul_left ⟨_,eq⟩
  have aux : q ∣ 4*N+1 := by
    apply cop.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_refl q)).mpr
    rw [show p*(4*N+1)+q = 4*W+4*p*N by rw [row]; ring,
      show 4*W+4*p*N = 4*(W+p*N) by ring]
    exact dvd_mul_of_dvd_right div _
  let u := (W+p*N)/q
  have eu : q*u = W+p*N := Nat.mul_div_cancel' div
  have hu : 0 < u := Nat.pos_of_mul_pos_left (by omega : 0 < q*u)
  have reduced : d*u = W*y := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [show q*(d*u) = d*(q*u) by ring,eu,eq]
  refine ⟨aux,div,hw,hy,Nat.mul_pos hp hu,?_⟩
  change 4*W*y*(p*u) = p*(W*y+W*(p*u)+y*(p*u))
  calc
    _ = p*(p*y*u+(q*y)*u) := by rw [row]; ring
    _ = p*(p*y*u+p*W*u+d*u) := by rw [carry]; ring
    _ = _ := by rw [reduced]; ring

/-- No assumption of coprimality of q and p is required once
q = S+4r, d = Sr and S is a positive integer smaller than p. -/
theorem shiftedWitness (hp : p.Prime) (hs : 0 < S) (small : S < p)
    (old : 4*W₀ = p+S) (shift : q = S+4*r)
    (square : (W₀+r)^2 = S*r*N) (carry : q*y = W₀*(p+4*r)) :
    q ∣ 4*N+1 ∧ q ∣ W₀+r+p*N ∧
    ¬p ∣ W₀+r ∧ ¬p ∣ y ∧
    Decomposition p (W₀+r) y (p*((W₀+r+p*N)/q)) := by
  have ps : ¬p ∣ S := fun h => small.not_ge (Nat.le_of_dvd hs h)
  have row : 4*(W₀+r) = p+q := by omega
  have link : q*y = p*(W₀+r)+S*r := by
    rw [carry]
    calc
      _ = p*W₀+(4*W₀)*r := by ring
      _ = _ := by rw [old]; ring
  have inherits (e : p ∣ q*y) : p ∣ r := by
    rw [link] at e
    exact (hp.dvd_mul.mp ((Nat.dvd_add_iff_right (Nat.dvd_mul_right p _)).mpr e)).resolve_left ps
  have pq : ¬p ∣ q := by
    intro e
    have pr := inherits (dvd_mul_of_dvd_left e _)
    rw [shift] at e
    exact ps ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right pr 4)).mpr e)
  have pw : ¬p ∣ W₀+r := by
    intro h
    have he := dvd_mul_of_dvd_right h 4
    rw [row] at he
    exact pq ((Nat.dvd_add_iff_right (dvd_refl p)).mpr he)
  have py : ¬p ∣ y := by
    intro h
    have pr := inherits (dvd_mul_of_dvd_right h q)
    have h2 : p ∣ (W₀+r)^2 := by
      rw [square]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pr S) _
    exact pw (hp.dvd_of_dvd_pow h2)
  obtain ⟨aux,div,sol⟩ := squareWitness hp.pos (by omega)
    (hp.coprime_iff_not_dvd.mpr pq).symm row square link
  exact ⟨aux,div,pw,py,sol⟩

/-- Adding a multiple of t preserves the square divisibility by t. -/
private theorem squareShift {t x k : ℕ} : t ∣ (x+k*t)^2 ↔ t ∣ x^2 := by
  rw [show (x+k*t)^2 = x^2+t*(2*x*k+k^2*t) by ring]
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).symm

private theorem fourUnit {m : ℕ} (odd : m % 2 = 1) : m.Coprime 4 := by
  have h := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ m)
  exact h.symm.pow_right 2

/-- The two arithmetic checks in the original A,B formulation supply
the joint square divisor after the shift. -/
theorem jointSquare (hp : p.Prime) (res : p % 4 = 1) (hs : 0 < S) (small : S < p)
    (old : 4*W₀ = p+S) (minus : p = S+B*L) (split : A*B = S+4*r)
    (checkS : S ∣ (L+A)^2) (checkR : r ∣ ((L+2*A)/4)^2) :
    S*r ∣ (W₀+r)^2 := by
  have odd : S % 2 = 1 := by omega
  have evenB : ¬ 2 ∣ B := by
    intro h
    have := dvd_mul_of_dvd_right h A
    omega
  have sum : B*(L+2*A) = 4*(W₀+2*r) := by
    rw [show B*(L+2*A) = B*L+2*(A*B) by ring,split]
    omega
  have div : 4 ∣ L+2*A := by
    apply (fourUnit (show B % 2 = 1 by omega)).symm.dvd_of_dvd_mul_left
    exact ⟨_,sum⟩
  have lift : B*((L+2*A)/4) = W₀+2*r := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    rw [show 4*(B*((L+2*A)/4)) = B*(4*((L+2*A)/4)) by ring,
      Nat.mul_div_cancel' div,sum]
  have first : r ∣ W₀^2 := by
    apply (squareShift (k := 2)).mp
    rw [← lift,mul_pow]
    exact dvd_mul_of_dvd_right checkR _
  have cop : S.Coprime (4*W₀) := by
    rw [old,Nat.coprime_add_self_right]
    exact (hp.coprime_iff_not_dvd.mpr (fun h => small.not_ge (Nat.le_of_dvd hs h))).symm
  have disjoint := ((cop.of_dvd_right (Nat.dvd_mul_left W₀ 4)).pow_right 2).of_dvd_right first
  apply disjoint.mul_dvd_of_dvd_of_dvd
  · apply ((fourUnit odd).pow_right 2).dvd_of_dvd_mul_left
    have change : 4*(W₀+r) = B*(L+A)+S := by
      rw [show B*(L+A) = B*L+A*B by ring,split]
      omega
    rw [← mul_pow,change,show B*(L+A)+S = B*(L+A)+1*S by ring,squareShift,mul_pow]
    exact dvd_mul_of_dvd_right checkS _
  · simpa only [one_mul] using (squareShift (k := 1)).mpr first

/-- In the shifted solution the first two denominators are not
divisible by p.  The second one retains the entire factor R. -/
theorem retainedWitness (hp : p.Prime) (res : p % 4 = 1) (hs : 0 < S) (small : S < p)
    (old : 4*(T*R) = p+S) (source : A ∣ T)
    (minus : p = S+B*L) (split : A*B = S+4*r)
    (checkS : S ∣ (L+A)^2) (checkR : r ∣ ((L+2*A)/4)^2) :
    ∃ y z : ℕ, y = (T/A)*R*(L+A) ∧ R ∣ y ∧
      ¬p ∣ T*R+r ∧ ¬p ∣ y ∧ p ∣ z ∧ Decomposition p (T*R+r) y z := by
  obtain ⟨N,square⟩ := jointSquare hp res hs small old minus split checkS checkR
  have change : B*(L+A) = p+4*r := by
    rw [show B*(L+A) = B*L+A*B by ring,split]
    omega
  have link : A*B*((T/A)*R*(L+A)) = T*R*(p+4*r) := by
    calc
      _ = A*(T/A)*R*(B*(L+A)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' source,change]
  obtain ⟨_,_,pw,py,sol⟩ := shiftedWitness hp hs small old split square link
  exact ⟨_,_,rfl,dvd_mul_of_dvd_left (Nat.dvd_mul_left R (T/A)) _,
    pw,py,Nat.dvd_mul_right _ _,sol⟩

/-- The two square tests on the chosen split of the opposite shifts
suffice for the strictly ordered rational target. -/
theorem orderedOfSplit (hp : p.Prime) (res : p % 4 = 1) (hs : 0 < S) (small : S < p)
    (old : 4*(T*R) = p+S) (source : A ∣ T)
    (minus : p = S+B*L) (split : A*B = S+4*r)
    (checkS : S ∣ (L+A)^2) (checkR : r ∣ ((L+2*A)/4)^2) :
    OrderedTarget p := by
  obtain ⟨_,_,_,_,_,_,_,sol⟩ :=
    retainedWitness hp res hs small old source minus split checkS checkR
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res hp.eq_one_or_self_of_dvd sol)

section Refined

variable {u m k c : ℕ}

/-- The forward direction of the formulation using only a split R = um
of the old denominator. The two tests involve Tm+kc and Tm+2kc.
No factorization of p-S is needed as input. -/
theorem retainedOfRefinement (hp : p.Prime) (hs : 0 < S) (small : S < p)
    (old : 4*(T*(u*m)) = p+S) (source : A ∣ T)
    (left : c ∣ u) (right : k ∣ T^2) (split : A*B = S+4*(k*u*c))
    (testB : B ∣ T*m+2*k*c) (testS : S ∣ (T*m+k*c)^2) :
    ∃ y z : ℕ, u*m ∣ y ∧ ¬p ∣ T*(u*m)+k*u*c ∧ ¬p ∣ y ∧ p ∣ z ∧
      Decomposition p (T*(u*m)+k*u*c) y z := by
  have rs : k*u*c ∣ (T*(u*m))^2 := by
    rw [show k*u*c = k*(u*c) by ring,mul_pow,mul_pow]
    have part : u*c ∣ u^2 := by rw [pow_two]; exact Nat.mul_dvd_mul_left u left
    exact mul_dvd_mul right (dvd_mul_of_dvd_left part _)
  have unit : S.Coprime (4*(T*(u*m))) := by
    rw [old,Nat.coprime_add_self_right]
    exact (hp.coprime_iff_not_dvd.mpr (fun h => small.not_ge (Nat.le_of_dvd hs h))).symm
  have cop := ((unit.of_dvd_right (Nat.dvd_mul_left (T*(u*m)) 4)).pow_right 2).of_dvd_right rs
  have joint : S*(k*u*c) ∣ (T*(u*m)+k*u*c)^2 := by
    apply cop.mul_dvd_of_dvd_of_dvd
    · rw [show T*(u*m)+k*u*c = u*(T*m+k*c) by ring,mul_pow]
      exact dvd_mul_of_dvd_right testS _
    · simpa only [one_mul] using (squareShift (k := 1)).mpr rs
  have div : B ∣ p+4*(k*u*c) := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left B A)).mpr
    have move : p+4*(k*u*c)+A*B = 4*u*(T*m+2*k*c) := by
      rw [split,show 4*u*(T*m+2*k*c) = 4*(T*(u*m))+8*(k*u*c) by ring]
      omega
    rw [move]
    exact dvd_mul_of_dvd_right testB _
  obtain ⟨N,hN⟩ := joint
  obtain ⟨t,ht⟩ := source
  obtain ⟨v,hv⟩ := div
  have carry : A*B*(t*(u*m)*v) = T*(u*m)*(p+4*(k*u*c)) := by
    rw [ht,hv]
    ring
  obtain ⟨_,_,pw,py,sol⟩ := shiftedWitness hp hs small old split hN carry
  exact ⟨_,_,dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _,pw,py,Nat.dvd_mul_right _ _,sol⟩

theorem orderedOfRefinement (hp : p.Prime) (res : p % 4 = 1)
    (hs : 0 < S) (small : S < p)
    (old : 4*(T*(u*m)) = p+S) (source : A ∣ T)
    (left : c ∣ u) (right : k ∣ T^2) (split : A*B = S+4*(k*u*c))
    (testB : B ∣ T*m+2*k*c) (testS : S ∣ (T*m+k*c)^2) :
    OrderedTarget p := by
  obtain ⟨_,_,_,_,_,_,sol⟩ :=
    retainedOfRefinement hp hs small old source left right split testB testS
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors res hp.eq_one_or_self_of_dvd sol)

/-- For S = 25*311 it suffices to test divisibility by 5*311 before
squaring. Both the residue of p and the lower bound on p follow
from the old row. -/
theorem orderedOf7775 (hp : p.Prime) (old : p+7775 = 288288*(u*m))
    (source : A ∣ 72072) (left : c ∣ u) (right : k ∣ 72072^2)
    (split : A*B = 7775+4*(k*u*c))
    (testB : B ∣ 72072*m+2*k*c) (testS : 1555 ∣ 72072*m+k*c) :
    OrderedTarget p := by
  have line : 4*(72072*(u*m)) = p+7775 := by omega
  apply orderedOfRefinement hp (by omega) (by decide) (by omega)
    line source left right split testB
  exact (show 7775 ∣ 1555^2 from ⟨311,by decide⟩).trans (pow_dvd_pow_of_dvd testS 2)

end Refined

end ErdosStraus.ShiftedCarry
