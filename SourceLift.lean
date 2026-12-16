import UpstreamTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Same-pattern lifts from smaller inputs

A row contains the parameters of a positive solution. The multiplier m
is 1 for the first pattern and s for the second. A compatible row, rather
than the mere solvability of a smaller input, is needed for the lifts.
-/

namespace ErdosStraus.SourceLift
open ErdosStraus.Universal ErdosStraus.Upstream

variable {p q c a d b s m k v : ℕ}

structure Row (p c a d b s m : ℕ) : Prop where
  hc : 0 < c
  ha : 0 < a
  hd : 0 < d
  hb : 0 < b
  hs : 0 < s
  sum : a+d = b*s
  bal : (m = 1 ∧ 4*c*a*d = p*s+1) ∨ (m = s ∧ 4*c*a*d = p+s)

theorem Row.swap (h : Row p c a d b s m) : Row p c d a b s m := by
  refine ⟨h.hc, h.hd, h.ha, h.hb, h.hs, by rw [Nat.add_comm, h.sum], ?_⟩
  rw [show 4*c*d*a = 4*c*a*d by ring]
  exact h.bal

theorem Row.solution (h : Row p c a d b s m) (hp : 0 < p) :
    ∃ x y z, Decomposition p x y z := by
  obtain ⟨hc, ha, hd, hb, _, sum, bal⟩ := h
  rcases bal with ⟨_, eq⟩ | ⟨_, eq⟩
  · refine ⟨c*a*b, c*d*b, p*c*a*d, by positivity, by positivity, by positivity, ?_⟩
    have e : 4*c*a*d*b = p*(a+d)+b := by rw [eq, sum]; ring
    calc
      _ = p*c^2*a*d*b*(4*c*a*d*b) := by ring
      _ = _ := by rw [e]; ring
  · refine ⟨p*c*a*b, p*c*d*b, c*a*d, by positivity, by positivity, by positivity, ?_⟩
    have e : 4*c*a*d*b = p*b+(a+d) := by rw [eq, sum]; ring
    calc
      _ = p^2*c^2*a*d*b*(4*c*a*d*b) := by ring
      _ = _ := by rw [e]; ring

theorem Row.ordered (h : Row p c a d b s m) (hp : p.Prime) (r : p % 4 = 1) :
    OrderedTarget p := by
  obtain ⟨_, _, _, decomp⟩ := h.solution hp.pos
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors r hp.eq_one_or_self_of_dvd decomp)

/-- Add a multiple of s at one end. The step depends on the pattern. -/
theorem Row.lift (h : Row q c a d b s m) (step : p = q+4*c*a*m*k) :
    Row p c a (d+k*s) (b+k) s m := by
  refine ⟨h.hc, h.ha, Nat.add_pos_left h.hd _, Nat.add_pos_left h.hb _, h.hs,
    by rw [← Nat.add_assoc, h.sum]; ring, ?_⟩
  rcases h.bal with ⟨hm, e⟩ | ⟨hm, e⟩
  · exact Or.inl ⟨hm, by rw [Nat.mul_add, e, step, hm]; ring⟩
  · exact Or.inr ⟨hm, by rw [Nat.mul_add, e, step, hm]; ring⟩

theorem orderedOfStep (hp : p.Prime) (r : p % 4 = 1) (h : Row q c a d b s m)
    (le : q ≤ p) (hit : 4*c*a*m ∣ p-q) : OrderedTarget p := by
  obtain ⟨k, hk⟩ := hit
  exact (h.lift (k := k) (p := p) (by omega)).ordered hp r

/-- For the second pattern keep b fixed and move s by a multiple of four. -/
theorem liftShift (h : Row q c a d b s s) (e : 4*c*a*d = q+s)
    (step : p = q+4*(4*c*a*b-1)*k) :
    Row p c a (d+4*b*k) b (s+4*k) (s+4*k) := by
  have pos : 0 < 4*c*a*b := by have := h.ha; have := h.hc; have := h.hb; positivity
  have inc : 4*(4*c*a*b-1)*k + 4*k = 4*(4*c*a*b)*k := by
    calc
      _ = 4*(4*c*a*b-1+1)*k := by ring
      _ = _ := by rw [Nat.sub_add_cancel pos]
  refine ⟨h.hc, h.ha, Nat.add_pos_left h.hd _, h.hb, Nat.add_pos_left h.hs _,
    by rw [← Nat.add_assoc, h.sum]; ring, Or.inr ⟨rfl, ?_⟩⟩
  rw [Nat.mul_add, e, step]
  nlinarith only [inc]

theorem orderedOfShift (hp : p.Prime) (r : p % 4 = 1) (h : Row q c a d b s s)
    (e : 4*c*a*d = q+s) (le : q ≤ p) (hit : 4*(4*c*a*b-1) ∣ p-q) : OrderedTarget p := by
  obtain ⟨k, hk⟩ := hit
  exact (liftShift h e (k := k) (p := p) (by omega)).ordered hp r

/-- A strict cut at either endpoint produces a smaller positive row. -/
theorem cut (h : Row p c a d b s m) (hb : 2 ≤ b)
    (hv : 0 < v) (hd : d = v+k*s) (ratio : b*v ≤ d) :
    ∃ q j, 1 < q ∧ b*q < p ∧ p = q+4*c*a*m*k ∧ b = j+k ∧ Row q c a v j s m := by
  have hs := h.hs
  have ha := h.ha
  have hc := h.hc
  have eq : a+v + k*s = b*s := by rw [← h.sum, hd, Nat.add_assoc]
  have lt : k < b := Nat.lt_of_mul_lt_mul_right (by omega : k*s < b*s)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have sum : a+v = j*s := by rw [hj, Nat.add_mul] at eq; omega
  have jpos : 0 < j := by omega
  have ss : s ≤ a+v := by rw [sum]; exact Nat.le_mul_of_pos_left s jpos
  have lower : s+1 < 4*c*a*v := by
    have x := Nat.le_mul_of_pos_right a hv
    have y := Nat.le_mul_of_pos_left v ha
    have z := Nat.le_mul_of_pos_left (a*v) hc
    nlinarith only [ss, x, y, z, ha]
  have upper : b*(4*c*a*v) ≤ 4*c*a*d := by
    rw [show b*(4*c*a*v) = 4*c*a*(b*v) by ring]
    exact Nat.mul_le_mul_left _ ratio
  have dec : 4*c*a*m*k + 1 < p := by
    rcases h.bal with ⟨hm, e⟩ | ⟨hm, e⟩
    · rw [hd, Nat.mul_add] at e
      rw [hm]
      apply Nat.lt_of_mul_lt_mul_right (a := s)
      nlinarith only [lower, e]
    · rw [hd, Nat.mul_add] at e
      rw [hm]
      nlinarith only [lower, e]
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show 4*c*a*m*k ≤ p by omega)
  have sz : 1 < q := by omega
  refine ⟨q, j, sz, ?_, by omega, by omega, hc, ha, hv, jpos, hs, sum, ?_⟩
  · rcases h.bal with ⟨hm, e⟩ | ⟨hm, e⟩
    · have src : 4*c*a*v = q*s+1 := by
        rw [hd, Nat.mul_add] at e
        rw [hm] at hq
        nlinarith only [e, congrArg (· * s) hq]
      rw [src, e] at upper
      apply Nat.lt_of_mul_lt_mul_right (a := s)
      nlinarith only [upper, hb]
    · have src : 4*c*a*v = q+s := by
        rw [hd, Nat.mul_add] at e
        rw [hm] at hq
        nlinarith only [e, hq]
      rw [src, e] at upper
      nlinarith only [upper, Nat.mul_le_mul_right s hb, hs]
  · rcases h.bal with ⟨hm, e⟩ | ⟨hm, e⟩
    · rw [hd, Nat.mul_add] at e
      rw [hm] at hq
      exact Or.inl ⟨hm, by nlinarith only [e, congrArg (· * s) hq]⟩
    · rw [hd, Nat.mul_add] at e
      rw [hm] at hq
      exact Or.inr ⟨hm, by nlinarith only [e, hq]⟩

private theorem endNotDvd (hp : p.Prime) (h : Row p c a d b s m) (hs : 1 < s) :
    ¬s ∣ d := by
  intro div
  have hd : s ∣ 4*c*a*d := dvd_mul_of_dvd_right div _
  rcases h.bal with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e] at hd
    exact (Nat.ne_of_gt hs) (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right
      (Nat.dvd_mul_left s p)).mpr hd))
  · rw [e] at hd
    have dp := (Nat.dvd_add_iff_left (dvd_refl s)).mpr hd
    have sp := (hp.eq_one_or_self_of_dvd s dp).resolve_left (Nat.ne_of_gt hs)
    have y := Nat.le_mul_of_pos_left d h.ha
    have z := Nat.le_mul_of_pos_left (a*d) h.hc
    have w := Nat.le_of_dvd h.hd div
    rw [sp] at e w
    have heq : 4*(c*(a*d)) = p+p := by rw [← e]; ring
    omega

/-- A row with b at least two has a one-end predecessor below p / b.
The disjunction specifies which endpoint is held fixed. -/
theorem descend (hp : p.Prime) (h : Row p c a d b s m) (hs : 1 < s)
    (hb : 2 ≤ b) :
    ∃ q j k v, 1 < q ∧ b*q < p ∧ b = j+k ∧
      ((d = v+k*s ∧ p = q+4*c*a*m*k ∧ Row q c a v j s m) ∨
       (a = v+k*s ∧ p = q+4*c*d*m*k ∧ Row q c d v j s m)) := by
  have e := h.sum
  have hu : 0 < a%s := Nat.pos_of_ne_zero (fun hx =>
    endNotDvd hp h.swap hs (Nat.dvd_of_mod_eq_zero hx))
  have hv : 0 < d%s := Nat.pos_of_ne_zero (fun hx =>
    endNotDvd hp h hs (Nat.dvd_of_mod_eq_zero hx))
  have hu' := Nat.mod_lt a h.hs
  have hv' := Nat.mod_lt d h.hs
  have rem : (a%s+d%s)%s = 0 := by rw [← Nat.add_mod, e, Nat.mul_mod_left]
  have sum : a%s+d%s = s := by
    have lower : s ≤ a%s+d%s := by
      by_contra! hsmall
      rw [Nat.mod_eq_of_lt hsmall] at rem
      omega
    rw [Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt (by omega)] at rem
    omega
  have both : b*(a%s) + b*(d%s) = a+d := by rw [← Nat.mul_add, sum, e]
  by_cases small : b*(d%s) ≤ d
  · have eq : d = d%s+(d/s)*s := by rw [Nat.mul_comm, Nat.mod_add_div]
    obtain ⟨q,j,hq,lt,step,hj,row⟩ := cut h hb hv eq small
    exact ⟨q,j,_,_,hq,lt,hj,Or.inl ⟨eq,step,row⟩⟩
  · have eq : a = a%s+(a/s)*s := by rw [Nat.mul_comm, Nat.mod_add_div]
    obtain ⟨q,j,hq,lt,step,hj,row⟩ := cut h.swap hb hu eq (by omega)
    exact ⟨q,j,_,_,hq,lt,hj,Or.inr ⟨eq,step,row⟩⟩

/-- At b = 1 in the second pattern, shortening d by a multiple of four
gives a predecessor below half as soon as d is at least five. -/
theorem descendSecond (h : Row p c a d 1 s s) (e : 4*c*a*d = p+s) (large : 5 ≤ d) :
    ∃ q k v, 1 < q ∧ 2*q < p ∧ d = v+4*k ∧ p = q+4*(4*c*a-1)*k ∧
      Row q c a v 1 (a+v) (a+v) ∧ 4*c*a*v = q+(a+v) := by
  let v := (d-1)%4+1
  let k := (d-1)/4
  have hv : 0 < v := by unfold v; omega
  have hd : d = v+4*k := by unfold v k; omega
  have cutV : 2*v ≤ d := by unfold v; omega
  have hc := h.hc
  have ha := h.ha
  have low : a+v+1 < 4*c*a*v := by
    have x := Nat.le_mul_of_pos_right a hv
    have y := Nat.le_mul_of_pos_left v ha
    have z := Nat.le_mul_of_pos_left (a*v) hc
    nlinarith only [x, y, z, ha]
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show a+v ≤ 4*c*a*v by omega)
  have eq : 4*c*a*v = q+(a+v) := by omega
  have src : Row q c a v 1 (a+v) (a+v) :=
    ⟨hc, ha, hv, by decide, by omega, by ring, Or.inr ⟨rfl, eq⟩⟩
  have sum : a+d = s := by simpa using h.sum
  have shift := (liftShift src eq (k := k) rfl).bal
  have eq' : 4*c*a*d = q+4*(4*c*a-1)*k+s := by
    rcases shift with ⟨small, _⟩ | ⟨_, bal⟩
    · omega
    · rw [Nat.mul_one, Nat.mul_one] at bal
      rwa [← hd, show a+v+4*k = s by omega] at bal
  refine ⟨q,k,v,by omega,?_,hd,by omega,src,eq⟩
  have pos : 0 < 4*c*a := by positivity
  have w := Nat.mul_le_mul_left (4*c*a-1) cutV
  have larger : 2*q+a ≤ p := by
    have step := congrArg (fun z => z*d) (Nat.sub_add_cancel pos)
    have step' := congrArg (fun z => z*v) (Nat.sub_add_cancel pos)
    dsimp at step step'
    nlinarith only [w, step, step', sum, e, eq]
  omega

/-- Only the two displayed small congruences are needed to exclude d ≤ 4. -/
theorem secondLarge (h : Row p c a d 1 s s) (e : 4*c*a*d = p+s)
    (lt : a < d) (r : p % 8 = 1) (r3 : p % 3 = 1) : 5 ≤ d := by
  have sum : a+d = s := by simpa using h.sum
  have ha := h.ha
  have sres : s % 4 = 3 := by
    rw [show 4*c*a*d = 4*(c*a*d) by ring] at e
    omega
  by_contra! small
  have cases : (a = 1 ∧ d = 2) ∨ (a = 3 ∧ d = 4) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- A smaller source whose indicated period reaches p. -/
def FromSmaller (p : ℕ) : Prop :=
  ∃ q c a d b s m, 1 < q ∧ 2*q < p ∧ q % 4 = 1 ∧ Row q c a d b s m ∧
    (4*c*a*m ∣ p-q ∨ (m = s ∧ 4*c*a*d = q+s ∧ 4*(4*c*a*b-1) ∣ p-q))

theorem orderedOfSmaller (hp : p.Prime) (r : p % 4 = 1) (h : FromSmaller p) :
    OrderedTarget p := by
  obtain ⟨q,c,a,d,b,s,m,_,lt,_,row,hit⟩ := h
  rcases hit with step | ⟨rfl,e,step⟩
  · exact orderedOfStep hp r row (by omega) step
  · exact orderedOfShift hp r row e (by omega) step

/-- Either the row has a smaller predecessor, or it is a first-pattern
row with b = 1. No assumption on solutions of other primes is needed. -/
theorem smallerOrBoundary (hp : p.Prime) (r : p % 8 = 1) (r3 : p % 3 = 1)
    (h : Row p c a d b s m) (lt : a < d) (hs : 1 < s) :
    FromSmaller p ∨ (b = 1 ∧ m = 1 ∧ 4*c*a*d = p*(a+d)+1) := by
  by_cases hb : 2 ≤ b
  · obtain ⟨q,j,k,v,hq,sz,_,side⟩ := descend hp h hs hb
    have bound := Nat.mul_le_mul_right q hb
    left
    rcases side with ⟨_,step,row⟩ | ⟨_,step,row⟩
    · refine ⟨q,c,a,v,j,s,m,hq,by omega,?_,row,Or.inl ⟨k,by omega⟩⟩
      rw [show 4*c*a*m*k = 4*(c*a*m*k) by ring] at step
      omega
    · refine ⟨q,c,d,v,j,s,m,hq,by omega,?_,row,Or.inl ⟨k,by omega⟩⟩
      rw [show 4*c*d*m*k = 4*(c*d*m*k) by ring] at step
      omega
  · have one : b = 1 := by have := h.hb; omega
    subst b
    rcases h.bal with ⟨hm,e⟩ | ⟨hm,e⟩
    · have sum : a+d = s := by simpa using h.sum
      exact Or.inr ⟨rfl, hm, by rwa [sum]⟩
    · subst m
      obtain ⟨q,k,v,hq,ltq,_,step,row,eq⟩ :=
        descendSecond h e (secondLarge h e lt r r3)
      left
      refine ⟨q,c,a,v,1,a+v,a+v,hq,ltq,?_,row,Or.inr ⟨rfl,eq,k,?_⟩⟩
      · rw [show 4*(4*c*a-1)*k = 4*((4*c*a-1)*k) by ring] at step
        omega
      · rw [Nat.mul_one]; omega

end ErdosStraus.SourceLift
