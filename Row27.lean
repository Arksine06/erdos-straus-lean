import UpstreamTarget
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# The inverse row of index 27

For 27 p + 1 = 572 Y, the product of the two free factors has
budget 143 Y. The kernel checks a six-residue criterion. Signed
weights then bound any number of actual factors without assuming
either primality or a complete factorization of the quotient.
-/

namespace ErdosStraus.Row27

open ErdosStraus.Upstream ErdosStraus.Universal

variable {p Y x y : ℕ}

/-- A hit on this particular Type I row. -/
def Hit (Y : ℕ) : Prop :=
  ∃ a b : ℕ, a*b ∣ 143*Y ∧ 27 ∣ a+b

/-- The exact six residues for the divisors of a missed quotient. -/
def allowed : List ℕ := [25, 5, 1, 11, 13, 8]

theorem quotientResidue (row : 27*p+1 = 572*Y) : Y%27 = 11 := by
  omega

/-- The integer identity uses the same factor 143 Y as the hit test. -/
theorem witnesses {a b d k : ℕ} (positive : 0 < p)
    (row : 27*p+1 = 572*Y) (prod : 143*Y = a*b*d) (add : a+b = 27*k) :
    Decomposition p (d*k*a) (d*k*b) (p*(143*Y)) := by
  have ab : 0 < a*b*d := by omega
  have dab := Nat.pos_of_mul_pos_right ab
  have ha := Nat.pos_of_mul_pos_right dab
  have hb := Nat.pos_of_mul_pos_left dab
  have hd := Nat.pos_of_mul_pos_left ab
  have hk : 0 < k := by omega
  refine ⟨Nat.mul_pos (Nat.mul_pos hd hk) ha, Nat.mul_pos (Nat.mul_pos hd hk) hb,
    Nat.mul_pos positive (by omega), ?_⟩
  have main : 4*(143*Y) = 27*p+1 := by omega
  have relation : 27*(d*k*a)*(d*k*b) = (143*Y)*(d*k*a+d*k*b) := by
    rw [prod, ← Nat.mul_add, add]
    ring
  calc
    _ = p*(4*(143*Y))*((d*k*a)*(d*k*b)) := by ring
    _ = p*((d*k*a)*(d*k*b)+p*(27*(d*k*a)*(d*k*b))) := by rw [main]; ring
    _ = _ := by rw [relation]; ring

theorem orderedOfHit (hp : p.Prime) (row : 27*p+1 = 572*Y) (hit : Hit Y) :
    OrderedTarget p := by
  obtain ⟨a,b,⟨d,prod⟩,⟨k,add⟩⟩ := hit
  exact (strictIffOrderedTarget hp.pos).mp
    (ErdosStraus.Order.strictOfPrimeDivisors (by omega : p%4 = 1)
      hp.eq_one_or_self_of_dvd (witnesses hp.pos row prod add))

/-! Complementary divisors may be used separately or on opposite sides. -/

private def reserve : List (ℕ × ℕ) :=
  [(1,143), (1,13), (1,11), (1,1), (11,1), (13,1), (143,1)]

private def caught (u v : ℕ) : Bool :=
  reserve.any fun z => decide (z.1*z.2 ∣ 143 ∧ 27 ∣ z.1*u + z.2*v)

set_option maxHeartbeats 600000 in
private theorem tests : ∀ u v : Fin 27, u.val*v.val%27 = 11 →
    u.val ∈ allowed ∨ caught u.val 1 = true ∨
      caught v.val 1 = true ∨ caught u.val v.val = true := by decide +kernel

private theorem hitOfCaught (dv : x*y ∣ Y) (ok : caught (x%27) (y%27) = true) :
    Hit Y := by
  obtain ⟨⟨a,b⟩,_,test⟩ := List.any_eq_true.mp ok
  simp only [decide_eq_true_eq] at test
  refine ⟨a*x,b*y,?_,?_⟩
  · rw [show a*x*(b*y) = (a*b)*(x*y) by ac_rfl]
    exact mul_dvd_mul test.1 dv
  · have eq := ((Nat.mod_modEq x 27).mul_left a).add ((Nat.mod_modEq y 27).mul_left b)
    exact (eq.dvd_iff (dvd_refl 27)).mp test.2

/-- A single offending divisor suffices, even when it is composite. -/
theorem hitOfDivisor (res : Y%27 = 11) (dv : x ∣ Y) (bad : x%27 ∉ allowed) :
    Hit Y := by
  obtain ⟨y,h⟩ := dv
  have eq : x%27*(y%27)%27 = 11 := by rw [← Nat.mul_mod, ← h, res]
  have cases := tests ⟨x%27,Nat.mod_lt _ (by decide)⟩
    ⟨y%27,Nat.mod_lt _ (by decide)⟩ eq
  rcases cases with ok | ok | ok | ok
  · exact (bad ok).elim
  · exact hitOfCaught (x := x) (y := 1) (by rw [h, Nat.mul_one]; exact dvd_mul_right _ _) ok
  · exact hitOfCaught (x := y) (y := 1) (by rw [h, Nat.mul_one]; exact dvd_mul_left _ _) ok
  · exact hitOfCaught (x := x) (y := y) (dvd_of_eq h.symm) ok

theorem orderedOfDivisor (hp : p.Prime) (row : 27*p+1 = 572*Y)
    (dv : x ∣ Y) (bad : x%27 ∉ allowed) : OrderedTarget p :=
  orderedOfHit hp row (hitOfDivisor (quotientResidue row) dv bad)

theorem necessary (hp : p.Prime) (row : 27*p+1 = 572*Y)
    (miss : ¬ OrderedTarget p) (dv : x ∣ Y) : x%27 ∈ allowed := by
  by_contra bad
  exact miss (orderedOfDivisor hp row dv bad)

/-! If all six tests hold, even the larger menu of independent
divisors of 143 Y contains no opposite pair. -/

private def half : List ℕ := [25, 5, 1, 11, 13, 8, 7, 23, 10]

private theorem divisorHalf (safe : ∀ x, x ∣ Y → x%27 ∈ allowed)
    (dv : x ∣ 143*Y) : x%27 ∈ half := by
  obtain ⟨a,b,da,db,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  have small : ∀ u : Fin 144, u.val ∣ 143 → u.val%27 ∈ [1,11,13,8] := by decide
  have join : ∀ u v : Fin 27, u.val ∈ [1,11,13,8] →
      v.val ∈ allowed → u.val*v.val%27 ∈ half := by decide +kernel
  have ha := Nat.le_of_dvd (by decide : 0 < 143) da
  rw [Nat.mul_mod]
  exact join ⟨a%27,Nat.mod_lt _ (by decide)⟩ ⟨b%27,Nat.mod_lt _ (by decide)⟩
    (small ⟨a,by omega⟩ da) (safe b db)

theorem noPair (safe : ∀ x, x ∣ Y → x%27 ∈ allowed)
    (dx : x ∣ 143*Y) (dy : y ∣ 143*Y) : ¬ 27 ∣ x+y := by
  have tab : ∀ u v : Fin 27, u.val ∈ half → v.val ∈ half →
      ¬ 27 ∣ u.val+v.val := by decide +kernel
  have nope := tab ⟨x%27,Nat.mod_lt _ (by decide)⟩ ⟨y%27,Nat.mod_lt _ (by decide)⟩
    (divisorHalf safe dx) (divisorHalf safe dy)
  exact fun h => nope ((((Nat.mod_modEq x 27).add (Nat.mod_modEq y 27)).dvd_iff
    (dvd_refl 27)).mpr h)

/-- The failure criterion concerns this row only. -/
theorem noHitIff (res : Y%27 = 11) :
    ¬ Hit Y ↔ ∀ x, x ∣ Y → x%27 ∈ allowed := by
  constructor
  · intro miss x dv
    by_contra bad
    exact miss (hitOfDivisor res dv bad)
  · rintro safe ⟨a,b,dv,ok⟩
    exact noPair safe (dvd_of_mul_right_dvd dv) (dvd_of_mul_left_dvd dv) ok

/-- The two progressions both give an integral quotient. -/
theorem parameters
    (branch : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921) :
    27*p+1 = 572*((27*p+1)/572) := by
  have dv : 572 ∣ 27*p+1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod,
      ← Nat.mod_mod_of_dvd p (by decide : 572 ∣ 3149546400)]
    rcases branch with h | h <;> rw [h]
  exact (Nat.mul_div_cancel' dv).symm


/-! A pair of natural numbers represents a signed exponent.
The positive and negative parts are never both nonzero. -/

private def pos : ℕ → ℕ
  | 11 => 1
  | 13 => 2
  | 8 => 3
  | _ => 0

private def neg : ℕ → ℕ
  | 5 => 1
  | 25 => 2
  | _ => 0

def up (x : ℕ) := pos (x%27)
def down (x : ℕ) := neg (x%27)

def positive : List ℕ → ℕ
  | [] => 0
  | x::L => up x + positive L

def negative : List ℕ → ℕ
  | [] => 0
  | x::L => down x + negative L

private theorem digit (hx : x%27 ∈ allowed) :
    up x ≤ 3 ∧ down x ≤ 2 ∧ (up x = 0 ∨ down x = 0) ∧
    (up x = 0 → down x = 0 → x%27 = 1) := by
  have cert : ∀ z : Fin 27, z.val ∈ allowed →
      pos z.val ≤ 3 ∧ neg z.val ≤ 2 ∧ (pos z.val = 0 ∨ neg z.val = 0) ∧
      (pos z.val = 0 → neg z.val = 0 → z.val = 1) := by decide
  exact cert ⟨x%27,Nat.mod_lt _ (by decide)⟩ hx

private theorem addDigit (hx : x%27 ∈ allowed) (hy : y%27 ∈ allowed)
    (prod : (x*y)%27 ∈ allowed) :
    up (x*y)+down x+down y = down (x*y)+up x+up y := by
  have cert : ∀ u v : Fin 27, u.val ∈ allowed → v.val ∈ allowed →
      (u.val*v.val)%27 ∈ allowed →
      pos ((u.val*v.val)%27)+neg u.val+neg v.val =
        neg ((u.val*v.val)%27)+pos u.val+pos v.val := by decide +kernel
  unfold up down
  rw [Nat.mul_mod] at prod ⊢
  exact cert ⟨x%27,Nat.mod_lt _ (by decide)⟩ ⟨y%27,Nat.mod_lt _ (by decide)⟩ hx hy prod

private theorem closeDigit (hx : x%27 ∈ allowed) (hy : y%27 ∈ allowed)
    (hu : up x + up y ≤ 3) (hd : down x + down y ≤ 2) :
    (x*y)%27 ∈ allowed := by
  have cert : ∀ u v : Fin 27, u.val ∈ allowed → v.val ∈ allowed →
      pos u.val + pos v.val ≤ 3 → neg u.val + neg v.val ≤ 2 →
      (u.val*v.val)%27 ∈ allowed := by decide +kernel
  rw [Nat.mul_mod]
  exact cert ⟨x%27,Nat.mod_lt _ (by decide)⟩ ⟨y%27,Nat.mod_lt _ (by decide)⟩ hx hy hu hd

/-- Split a list into an actual positive product and an actual negative
product. The divisor hypothesis rules out wrapping at every step. -/
private theorem separate (safe : ∀ x, x ∣ Y → x%27 ∈ allowed)
    (L : List ℕ) (dv : L.prod ∣ Y) :
    ∃ a b : ℕ, a*b = L.prod ∧ up a = positive L ∧ down a = 0 ∧
      up b = 0 ∧ down b = negative L := by
  induction L with
  | nil => exact ⟨1,1,rfl,rfl,rfl,rfl,rfl⟩
  | cons x L ih =>
    rw [List.prod_cons] at dv ⊢
    rw [positive, negative]
    have hx := safe x ((dvd_mul_right x L.prod).trans dv)
    obtain ⟨a,b,ab,pa,na,pb,nb⟩ := ih (dvd_of_mul_left_dvd dv)
    rw [← ab] at dv ⊢
    rcases (digit hx).2.2.1 with h | h
    · have rem : a*(x*b) ∣ Y := by rwa [show a*(x*b) = x*(a*b) by ac_rfl]
      have old := safe b (dvd_of_mul_left_dvd (dvd_of_mul_left_dvd dv))
      have new := safe (x*b) (dvd_of_mul_left_dvd rem)
      have eq := addDigit hx old new
      have sign := (digit new).2.2.1
      refine ⟨a,x*b,by ac_rfl,?_,na,?_,?_⟩ <;> omega
    · have rem : x*a*b ∣ Y := by rwa [Nat.mul_assoc]
      have old := safe a (dvd_of_mul_right_dvd (dvd_of_mul_left_dvd dv))
      have new := safe (x*a) (dvd_of_mul_right_dvd rem)
      have eq := addDigit hx old new
      have sign := (digit new).2.2.1
      refine ⟨x*a,b,by ac_rfl,?_,?_,pb,?_⟩ <;> omega

/-- The two budgets hold for partial lists of arbitrary blocks. -/
theorem budget (res : Y%27 = 11) (miss : ¬ Hit Y)
    (L : List ℕ) (dv : L.prod ∣ Y) :
    positive L ≤ 3 ∧ negative L ≤ 2 ∧ positive L+negative L ≤ 5 := by
  have safe := (noHitIff res).mp miss
  obtain ⟨a,b,ab,pa,_,_,nb⟩ := separate safe L dv
  rw [← ab] at dv
  have high := (digit (safe a (dvd_of_mul_right_dvd dv))).1
  have low := (digit (safe b (dvd_of_mul_left_dvd dv))).2.1
  omega

/-- The signed sum of a complete list is exactly one as an integer. -/
theorem balance (res : Y%27 = 11) (miss : ¬ Hit Y)
    (L : List ℕ) (complete : L.prod = Y) :
    positive L = negative L + 1 := by
  have safe := (noHitIff res).mp miss
  obtain ⟨a,b,ab,pa,na,pb,nb⟩ := separate safe L (dvd_of_eq complete)
  have full := ab.trans complete
  have dv := dvd_of_eq full
  have eq := addDigit (safe a (dvd_of_mul_right_dvd dv))
    (safe b (dvd_of_mul_left_dvd dv)) (safe (a*b) dv)
  have pu : up (a*b) = 1 := by rw [up, full, res]; rfl
  have nu : down (a*b) = 0 := by rw [down, full, res]; rfl
  omega

private theorem countWeight (safe : ∀ x, x ∣ Y → x%27 ∈ allowed)
    (L : List ℕ) (dv : L.prod ∣ Y) (nontriv : ∀ x ∈ L, x%27 ≠ 1) :
    L.length ≤ positive L+negative L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.prod_cons] at dv
    have dx := digit (safe x (dvd_of_mul_right_dvd dv))
    have nz := nontriv x (by simp)
    have rest := ih (dvd_of_mul_left_dvd dv) (fun t h => nontriv t (List.mem_cons_of_mem _ h))
    rw [List.length_cons, positive, negative]
    omega

/-- The factors may repeat and their product may be a proper divisor. -/
theorem atMostFive (res : Y%27 = 11) (miss : ¬ Hit Y)
    (L : List ℕ) (dv : L.prod ∣ Y) (nontriv : ∀ x ∈ L, x%27 ≠ 1) :
    L.length ≤ 5 :=
  (countWeight ((noHitIff res).mp miss) L dv nontriv).trans (budget res miss L dv).2.2

theorem orderedOfExcess (hp : p.Prime) (row : 27*p+1 = 572*Y)
    (L : List ℕ) (dv : L.prod ∣ Y) (big : 3 < positive L ∨ 2 < negative L) :
    OrderedTarget p := by
  apply orderedOfHit hp row
  by_contra miss
  have bounds := budget (quotientResidue row) miss L dv
  omega

theorem orderedOfSix (hp : p.Prime) (row : 27*p+1 = 572*Y)
    (L : List ℕ) (dv : L.prod ∣ Y) (nontriv : ∀ x ∈ L, x%27 ≠ 1)
    (six : 6 ≤ L.length) : OrderedTarget p := by
  apply orderedOfHit hp row
  by_contra miss
  have bound := atMostFive (quotientResidue row) miss L dv nontriv
  omega

/-- Three short divisibility certificates, each with residue seven. -/
theorem orderedOfPowers (hp : p.Prime) (row : 27*p+1 = 572*Y)
    (dv : 13^2 ∣ Y ∨ 11^2*13 ∣ Y ∨ 11^4 ∣ Y) : OrderedTarget p := by
  rcases dv with h | h | h <;> exact orderedOfDivisor hp row h (by decide)

theorem orderedDoubleNegative (hp : p.Prime)
    (branch : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921)
    (L : List ℕ) (dv : L.prod ∣ (27*p+1)/572) (nontriv : ∀ x ∈ L, x%27 ≠ 1)
    (six : 6 ≤ L.length) : OrderedTarget p :=
  orderedOfSix hp (parameters branch) L dv nontriv six


private theorem divisorOfBudget (L : List ℕ)
    (primes : ∀ x ∈ L, Nat.Prime x) (letters : ∀ x ∈ L, x%27 ∈ allowed)
    (high : positive L ≤ 3) (low : negative L ≤ 2) (dv : x ∣ L.prod) :
    x%27 ∈ allowed ∧ up x ≤ positive L ∧ down x ≤ negative L := by
  induction L generalizing x with
  | nil =>
    have hx : x = 1 := Nat.eq_one_of_dvd_one dv
    subst x
    decide
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rw [positive] at high
    rw [negative] at low
    rw [positive, negative]
    obtain ⟨u,v,du,dvv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
    obtain ⟨hv,pu,nu⟩ := ih (fun t ht => primes t (List.mem_cons_of_mem _ ht))
      (fun t ht => letters t (List.mem_cons_of_mem _ ht)) (by omega) (by omega) dvv
    rcases (primes a (by simp)).eq_one_or_self_of_dvd u du with rfl | rfl
    · rw [Nat.one_mul]
      exact ⟨hv,by omega,by omega⟩
    · have hu := letters u (by simp)
      have ok := closeDigit hu hv (by omega) (by omega)
      have eq := addDigit hu hv ok
      have sign := (digit ok).2.2.1
      exact ⟨ok,by omega,by omega⟩

/-- For a full prime list the signed budget is necessary and sufficient.
Only this reverse implication needs primality of the factors. -/
theorem noHitIffPrimeBudget (res : Y%27 = 11) (L : List ℕ)
    (primes : ∀ x ∈ L, Nat.Prime x) (complete : L.prod = Y) :
    ¬ Hit Y ↔ (∀ x ∈ L, x%27 ∈ allowed) ∧
      positive L = negative L + 1 ∧ positive L+negative L ≤ 5 := by
  constructor
  · intro miss
    refine ⟨?_,balance res miss L complete,(budget res miss L (dvd_of_eq complete)).2.2⟩
    intro x hx
    apply (noHitIff res).mp miss
    rw [← complete]
    exact List.dvd_prod hx
  · rintro ⟨letters,eq,small⟩
    apply (noHitIff res).mpr
    intro x dv
    rw [← complete] at dv
    exact (divisorOfBudget L primes letters (by omega) (by omega) dv).1


/-! The nonresidue digit is checked with mathlib's Jacobi symbol.
Here oddness of Y uses the stronger congruence modulo eight. -/

/-- Reciprocity for any actual divisor, regardless of primality. -/
theorem jacobiOfDivisor (row : 27*p+1 = 572*Y) (p8 : p%8 = 1)
    (dv : x ∣ Y) : jacobiSym (x : ℤ) p = jacobiSym (x : ℤ) 27 := by
  obtain ⟨z,hz⟩ := dv
  have oddY : Odd Y := Nat.odd_iff.mpr (by omega)
  rw [hz] at oddY row
  have ox := (Nat.odd_mul.mp oddY).1
  have swap : jacobiSym (-27) x = jacobiSym (x : ℤ) 27 := by
    rw [jacobiSym.neg _ ox]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ox) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, one_mul]
      exact (jacobiSym.quadratic_reciprocity_one_mod_four h (by decide : Odd 27)).symm
    · rw [ZMod.χ₄_nat_three_mod_four h, neg_one_mul]
      exact (jacobiSym.quadratic_reciprocity_three_mod_four h (by decide : 27%4 = 3)).symm
  have cast : 27*(p : ℤ)+1 = 572*(x*z : ℤ) := by exact_mod_cast row
  have congr : ((p : ℤ)*(-27)) % x = 1 % (x : ℤ) := by
    rw [show (p : ℤ)*(-27) = 1 + ((-572 : ℤ)*z)*x by linear_combination -cast,
      Int.add_mul_emod_self_right]
  have mul : jacobiSym (p : ℤ) x * jacobiSym (-27) x = 1 := by
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' congr, jacobiSym.one_left]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ox (by omega : p%4 = 1), ← swap]
  rcases jacobiSym.trichotomy (-27) x with h | h | h <;> rw [h] at mul ⊢ <;> omega

/-- The positive and negative weight have the same effect on parity. -/
theorem signOfDivisor (row : 27*p+1 = 572*Y) (p8 : p%8 = 1)
    (miss : ¬ Hit Y) (dv : x ∣ Y) :
    jacobiSym (x : ℤ) p = (-1 : ℤ)^(up x+down x) := by
  have hx := (noHitIff (quotientResidue row)).mp miss x dv
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [jacobiOfDivisor row p8 dv, jacobiSym.mod_left, ← Int.natCast_mod, up, down]
  rcases hx with h | h | h | h | h | h <;> rw [h] <;> norm_num [pos,neg]


private theorem countWeightSigns (row : 27*p+1 = 572*Y) (p8 : p%8 = 1)
    (miss : ¬ Hit Y) (L : List ℕ) (dv : L.prod ∣ Y) :
    let n := L.countP (fun x : ℕ => decide (jacobiSym (x : ℤ) p = -1))
    n ≤ positive L+negative L ∧ n%2 = (positive L+negative L)%2 := by
  induction L with
  | nil => exact ⟨Nat.zero_le _,rfl⟩
  | cons x L ih =>
    rw [List.prod_cons] at dv
    have dx := dvd_of_mul_right_dvd dv
    have sign := signOfDivisor row p8 miss dx
    have bounds := digit ((noHitIff (quotientResidue row)).mp miss x dx)
    have bit : (if decide (jacobiSym (x : ℤ) p = -1) then 1 else 0) =
        (up x+down x)%2 := by
      rw [sign]
      rcases (by omega : up x+down x = 0 ∨ up x+down x = 1 ∨
        up x+down x = 2 ∨ up x+down x = 3) with h | h | h | h <;> rw [h] <;> decide
    have tail := ih (dvd_of_mul_left_dvd dv)
    simp only [List.countP_cons, bit, positive, negative]
    omega

/-- A complete list has one, three or five negative Jacobi symbols.
When p is prime these are precisely its quadratic nonresidues.
The count retains multiplicity and does not require the entries to be prime. -/
theorem nonresidueCount (row : 27*p+1 = 572*Y) (p8 : p%8 = 1)
    (miss : ¬ Hit Y) (L : List ℕ) (complete : L.prod = Y) :
    let n := L.countP (fun x : ℕ => decide (jacobiSym (x : ℤ) p = -1))
    n = 1 ∨ n = 3 ∨ n = 5 := by
  have h := countWeightSigns row p8 miss L (dvd_of_eq complete)
  have b := budget (quotientResidue row) miss L (dvd_of_eq complete)
  have e := balance (quotientResidue row) miss L complete
  omega

private theorem separateShift {X A B D : ℕ} (unit : D.Coprime Y)
    (eq : A*Y+D = B*X ∨ B*X+D = A*Y) : Y.Coprime X := by
  apply Nat.coprime_of_dvd'
  intro k _ ky kx
  have dy := dvd_mul_of_dvd_right ky A
  have dx := dvd_mul_of_dvd_right kx B
  have kd : k ∣ D := by
    rcases eq with h | h
    · rw [← h] at dx
      exact (Nat.dvd_add_iff_right dy).mpr dx
    · rw [← h] at dy
      exact (Nat.dvd_add_iff_right dx).mpr dy
  exact (Nat.dvd_gcd kd ky).trans (dvd_of_eq unit)

private theorem shifted {X A B D k M : ℕ} (row : 27*p+1 = 572*Y) (h : p+k = M*X)
    (g : ℕ) (gp : 0 < g) (ag : g*A = 572) (bg : g*B = 27*M)
    (dg : g*D+1 = 27*k) : A*Y+D = B*X := by
  apply Nat.eq_of_mul_eq_mul_left gp
  rw [Nat.mul_add, ← Nat.mul_assoc, ag, ← row, ← Nat.mul_assoc g B, bg,
    Nat.mul_assoc, ← h, Nat.mul_add]
  omega

/-- The missed row forces disjoint support from seven other quotients.
The only extra progression hypothesis required here is modulo five. -/
theorem separated (row : 27*p+1 = 572*Y) (p5 : p%5 = 1) (miss : ¬ Hit Y)
    (X : ℕ) (other : p+143 = 144*X ∨ p+7775 = 288288*X ∨
      p+32 = 69*X ∨ 64*p+1 = 115*X ∨ p+11 = 12*X ∨
      p+23 = 24*X ∨ p+31 = 352*X) : Y.Coprime X := by
  have avoid (r : ℕ) (pr : r.Prime) (bad : r%27 ∉ allowed) : r.Coprime Y :=
    pr.coprime_iff_not_dvd.mpr (fun dv => miss (hitOfDivisor (quotientResidue row) dv bad))
  have c5 : Nat.Coprime 5 Y :=
    (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by clear other; omega)
  have c37 := avoid 37 (by decide) (by decide)
  rcases other with h | h | h | h | h | h | h
  · exact separateShift (A := 143) (B := 972)
      (c5.mul_left (avoid 193 (by decide +kernel) (by decide)))
      (Or.inl (shifted row h 4 (by decide) rfl rfl rfl))
  · exact separateShift (A := 1) (B := 13608)
      (avoid 367 (by decide +kernel) (by decide))
      (Or.inl (shifted row h 572 (by decide) rfl rfl rfl))
  · exact separateShift (A := 572) (B := 1863)
      (avoid 863 (by decide +kernel) (by decide))
      (Or.inl (shifted row h 1 (by decide) rfl rfl rfl))
  · apply separateShift (A := 36608) (B := 3105) c37
    right
    calc
      _ = 27*(115*X)+37 := by ring
      _ = 64*(27*p+1) := by rw [← h]; ring
      _ = _ := by rw [row]; ring
  · exact separateShift (A := 143) (B := 81)
      ((avoid 2 (by decide) (by decide)).mul_left c37)
      (Or.inl (shifted row h 4 (by decide) rfl rfl rfl))
  · exact separateShift (A := 143) (B := 162)
      (c5.mul_left (avoid 31 (by decide) (by decide)))
      (Or.inl (shifted row h 4 (by decide) rfl rfl rfl))
  · exact separateShift (A := 13) (B := 216)
      (avoid 19 (by decide) (by decide))
      (Or.inl (shifted row h 44 (by decide) rfl rfl rfl))

end ErdosStraus.Row27
