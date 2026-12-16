import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differences between two Type I parameter sets at the same a

No primality assumption is needed. The condition q < p ensures that
the integer q + p^2 m uniquely determines both q and m. Comparing
its values gives a divisor constraint on a.
-/

namespace ErdosStraus.AnchorDifference

/-- A point at fixed input and fixed positive parameter a. The positivity
of a, c, f and b follows from these equations. -/
structure Point (p a : ℕ) where
  c : ℕ
  f : ℕ
  b : ℕ
  q : ℕ
  m : ℕ
  pos : 0 < q
  small : q < p
  row : q+p = 4*c*a*f
  first : p*m+1 = 4*c*a*b
  second : q*m = 4*c*a^2+1

variable {p a : ℕ} (x y : Point p a)

namespace Point

include x

theorem posP : 1 < p := by have := x.pos; have := x.small; omega

theorem posM : 0 < x.m := Nat.pos_of_mul_pos_left (show 0 < x.q*x.m by rw [x.second]; omega)

theorem posScale : 0 < 4*x.c*a := Nat.pos_of_mul_pos_right
  (show 0 < 4*x.c*a*x.f by rw [← x.row]; have := x.pos; omega)

theorem posA : 0 < a := Nat.pos_of_mul_pos_left x.posScale

theorem posC : 0 < x.c := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right x.posScale)

theorem posF : 0 < x.f := Nat.pos_of_mul_pos_left
  (show 0 < 4*x.c*a*x.f by rw [← x.row]; have := x.pos; omega)

theorem posB : 0 < x.b := Nat.pos_of_mul_pos_left
  (show 0 < 4*x.c*a*x.b by rw [← x.first]; omega)

theorem sizeA : 2*a < p := by
  have hi := Nat.mul_le_mul_left (4*a)
    (show 1 ≤ x.c*x.f from Nat.mul_pos x.posC x.posF)
  linarith only [hi,x.row,x.small]

/-- Given q and m, the remaining parameters are unique. -/
theorem extQM (hq : x.q = y.q) (hm : x.m = y.m) : x = y := by
  have ch : x.c = y.c := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 4*a^2 by have := x.posA; positivity)
    have h := x.second
    rw [hq,hm,y.second] at h
    linarith only [h]
  have fh : x.f = y.f := by
    apply Nat.eq_of_mul_eq_mul_left x.posScale
    rw [← x.row,hq,ch,← y.row]
  have bh : x.b = y.b := by
    apply Nat.eq_of_mul_eq_mul_left x.posScale
    rw [← x.first,hm,ch,← y.first]
  cases x
  cases y
  simp_all only

/-- A positive integer of size at most (p+1)a+1. -/
theorem sizeM : x.m ≤ (p+1)*a+1 := by
  have e : x.q*x.m ≤ a*(p+x.q)+1 := by
    have hi := Nat.mul_le_mul_left (4*x.c*a^2) (show 1 ≤ x.f from x.posF)
    rw [x.second,add_comm p x.q,x.row]
    linarith only [hi]
  apply Nat.le_of_mul_le_mul_left _ x.pos
  have h := Nat.mul_le_mul_left (p*a+1) (show 1 ≤ x.q from x.pos)
  linarith only [e,h]

/-- When q is large, the multiplier has a correspondingly shorter range. -/
theorem scaledM : x.q*x.m ≤ a*(p+x.q)+1 := by
  have hi := Nat.mul_le_mul_left (4*x.c*a^2) (show 1 ≤ x.f from x.posF)
  rw [x.second,add_comm p x.q,x.row]
  linarith only [hi]

end Point

def J : ℤ := (x.c : ℤ)*x.f - y.c*y.f
def I : ℤ := ((x.m : ℤ)-y.m)/(4*a)
def K (p : ℕ) (j i : ℤ) : ℤ := j+(p : ℤ)^2*i

theorem shiftQ : (x.q : ℤ)-y.q = 4*a*J x y := by
  have r (z : Point p a) : (z.q : ℤ)+p = 4*z.c*a*z.f := by exact_mod_cast z.row
  unfold J
  linear_combination r x - r y

private theorem firstEq (z : Point p a) : (p : ℤ)*z.m+1 = 4*z.c*a*z.b := by
  exact_mod_cast z.first

private theorem secondEq (z : Point p a) : (z.q : ℤ)*z.m = 4*z.c*(a : ℤ)^2+1 := by
  exact_mod_cast z.second

theorem shiftM : (x.m : ℤ)-y.m = 4*a*I x y := by
  have unit : IsCoprime (4*(a : ℤ)) (p : ℤ) := by
    refine ⟨(x.c : ℤ)*x.b,-(x.m : ℤ),?_⟩
    linear_combination -(firstEq x)
  have dv : 4*(a : ℤ) ∣ (x.m : ℤ)-y.m := by
    apply unit.dvd_of_dvd_mul_left
    refine ⟨(x.c : ℤ)*x.b-y.c*y.b,?_⟩
    linear_combination firstEq x - firstEq y
  exact (Int.mul_ediv_cancel' dv).symm

private theorem rowEq (z : Point p a) : (z.q : ℤ)+p = 4*z.c*a*z.f := by
  exact_mod_cast z.row

theorem mixedDifference :
    J x y*x.m + y.q*I x y = a*((x.c : ℤ)-y.c) := by
  have ha : 4*(a : ℤ) ≠ 0 := by have := x.posA; positivity
  apply mul_left_cancel₀ ha
  linear_combination secondEq x - secondEq y - (x.m : ℤ)*shiftQ x y - (y.q : ℤ)*shiftM x y

/-- The common parameter divides a linear form in the two differences. -/
theorem dividesK : (a : ℤ) ∣ K p (J x y) (I x y) := by
  refine ⟨4*(x.c : ℤ)*x.b*J x y + 4*(y.c : ℤ)*y.f*p*I x y -
    p*((x.c : ℤ)-y.c),?_⟩
  unfold K
  linear_combination J x y * firstEq x + (p : ℤ)*I x y * rowEq y -
    (p : ℤ)*mixedDifference x y

/-- A stronger statement than nonvanishing. At fixed a the single
integer K relative to any fixed anchor determines the entire point. -/
theorem codeUnique (h : (x.q : ℤ)+(p : ℤ)^2*x.m = (y.q : ℤ)+(p : ℤ)^2*y.m) :
    x = y := by
  have eq : x.q+p^2*x.m = y.q+p^2*y.m := by exact_mod_cast h
  have pp : p ≤ p^2 := by nlinarith [x.posP]
  have xlt := x.small.trans_le pp
  have ylt := y.small.trans_le pp
  have qeq : x.q = y.q := by
    have he := congrArg (fun n : ℕ => n % (p^2)) eq
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xlt,Nat.mod_eq_of_lt ylt] using he
  apply x.extQM y qeq
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by omega)
  omega

theorem differenceCode :
    4*(a : ℤ)*K p (J x y) (I x y) =
    ((x.q : ℤ)+(p : ℤ)^2*x.m) - ((y.q : ℤ)+(p : ℤ)^2*y.m) := by
  unfold K
  linear_combination -(shiftQ x y) - (p : ℤ)^2*shiftM x y

theorem nonzeroK (ne : x ≠ y) : K p (J x y) (I x y) ≠ 0 := by
  intro eq
  have h := differenceCode x y
  rw [eq,mul_zero] at h
  exact ne (codeUnique x y (sub_eq_zero.mp h.symm))

theorem injectiveAt (z : Point p a) :
    Function.Injective (fun w : Point p a => K p (J w z) (I w z)) := by
  intro x y he
  apply codeUnique
  have e := congrArg (4*(a : ℤ) * ·) he
  change 4*(a : ℤ)*K p (J x z) (I x z) = 4*(a : ℤ)*K p (J y z) (I y z) at e
  rw [differenceCode,differenceCode] at e
  exact sub_left_inj.mp e

theorem boundJ : 4*(a : ℤ)*|J x y| < (p : ℤ) := by
  have hi := x.small
  have hj := y.small
  have e := congrArg (fun n : ℤ => |n|) (shiftQ x y)
  change |(x.q : ℤ)-y.q| = |4*(a : ℤ)*J x y| at e
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*(a : ℤ) by positivity)] at e
  rw [← e,abs_lt]
  omega

theorem boundI : 4*|I x y| ≤ (p : ℤ)+1 := by
  have lx := x.posM
  have ly := y.posM
  have ux : (x.m : ℤ) ≤ ((p : ℤ)+1)*a+1 := by exact_mod_cast x.sizeM
  have uy : (y.m : ℤ) ≤ ((p : ℤ)+1)*a+1 := by exact_mod_cast y.sizeM
  have e := congrArg (fun n : ℤ => |n|) (shiftM x y)
  change |(x.m : ℤ)-y.m| = |4*(a : ℤ)*I x y| at e
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*(a : ℤ) by positivity)] at e
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℤ) by exact_mod_cast x.posA)).mp
  rw [show (a : ℤ)*(4*|I x y|) = 4*a*|I x y| by ring,← e,abs_le,mul_comm (a : ℤ)]
  omega


/-- If the two q values are in the same interval, its length controls J. -/
theorem boundJInterval {T S : ℕ} (lx : T ≤ x.q) (ly : T ≤ y.q)
    (ux : x.q ≤ S) (uy : y.q ≤ S) :
    4*(a : ℤ)*|J x y| ≤ (S : ℤ)-T := by
  have e := congrArg (fun n : ℤ => |n|) (shiftQ x y)
  change |(x.q : ℤ)-y.q| = |4*(a : ℤ)*J x y| at e
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*(a : ℤ) by positivity)] at e
  rw [← e,abs_le]
  omega

private theorem intervalM {T : ℕ} (lo : T ≤ x.q) :
    T*x.m ≤ a*(p+T)+1 := by
  by_cases big : a ≤ x.m
  · have h' : T*x.m + x.q*a ≤ x.q*x.m+T*a := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le lo
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le big
      rw [hu,hv]
      linarith only [Nat.zero_le (u*v)]
    linarith only [x.scaledM,h']
  · have h := Nat.mul_le_mul_left T (le_of_not_ge big)
    linarith only [h,Nat.zero_le (a*p)]

/-- On the same interval the lower endpoint gives the reciprocal
improvement in the length of the multiplier range. -/
theorem boundIInterval {T : ℕ} (ht : 0 < T) (lx : T ≤ x.q) (ly : T ≤ y.q) :
    4*(T : ℤ)*|I x y| ≤ (p : ℤ)+T := by
  have single (s t : Point p a) (lo : T ≤ s.q) :
      (T : ℤ)*((s.m : ℤ)-t.m) ≤ a*((p : ℤ)+T) := by
    have upper : (T : ℤ)*s.m ≤ a*((p : ℤ)+T)+1 := by exact_mod_cast intervalM s lo
    have lower : (1 : ℤ) ≤ T*(t.m : ℤ) := by
      exact_mod_cast (show 1 ≤ T*t.m from Nat.mul_pos ht t.posM)
    linarith only [upper,lower]
  have e := congrArg (fun n : ℤ => |n|) (shiftM x y)
  change |(x.m : ℤ)-y.m| = |4*(a : ℤ)*I x y| at e
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*(a : ℤ) by positivity)] at e
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℤ) by exact_mod_cast x.posA)).mp
  rw [show (a : ℤ)*(4*T*|I x y|) = T*(4*a*|I x y|) by ring,← e,
    show (T : ℤ)*|(x.m : ℤ)-y.m| = |(T : ℤ)*((x.m : ℤ)-y.m)| by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ (T : ℤ) by positivity)],abs_le]
  constructor <;> linarith only [single x y lx,single y x ly]

/-- One reference point per nonempty parameter fiber. -/
abbrev Anchor (p : ℕ) := ∀ a : ℕ, Nonempty (Point p a) → Point p a

/-- Pairs the varying parameter with its point. -/
abbrev Sample (p : ℕ) := Σ a : ℕ, Point p a

noncomputable def chooseAnchor (p : ℕ) : Anchor p := fun _ h => Classical.choice h

namespace Sample

variable (ref : Anchor p)

def base (z : Sample p) : Point p z.1 := ref z.1 ⟨z.2⟩
def j (z : Sample p) := J z.2 (base ref z)
def i (z : Sample p) := I z.2 (base ref z)
def code (z : Sample p) := K p (j ref z) (i ref z)

theorem injective : Function.Injective (fun z : Sample p => (z.1,code ref z)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  obtain ⟨hab,eq⟩ := Prod.mk.inj he
  change a = b at hab
  subst b
  have same : x = y := injectiveAt (ref a ⟨x⟩) eq
  rw [same]

theorem fiberBound (S : Finset (Sample p)) (z : ℤ)
    (off : ∀ w ∈ S, w.2 ≠ base ref w) (constant : ∀ w ∈ S, code ref w = z) :
    S.card ≤ z.natAbs.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun w : Sample p => w.1)
  · intro w hw
    change w.1 ∈ z.natAbs.divisors
    rw [Nat.mem_divisors,← constant w hw]
    have div := Int.natAbs_dvd_natAbs.mpr (dividesK w.2 (base ref w))
    exact ⟨by simpa [code,j,i] using div,
      Int.natAbs_ne_zero.mpr (nonzeroK w.2 (base ref w) (off w hw))⟩
  · intro w hw v hv eq
    apply injective ref
    exact Prod.ext eq ((constant w hw).trans (constant v hv).symm)

/-- No bound on the size of a is assumed in this counting step. -/
theorem pairBound (S : Finset (Sample p)) (j₀ i₀ : ℤ)
    (off : ∀ w ∈ S, w.2 ≠ base ref w)
    (constants : ∀ w ∈ S, j ref w = j₀ ∧ i ref w = i₀) :
    S.card ≤ (K p j₀ i₀).natAbs.divisors.card := by
  apply fiberBound ref S _ off
  intro w hw
  unfold code
  rw [(constants w hw).1,(constants w hw).2]



/-- Sum over any finite collection of possible differences. -/
theorem sumBound (S : Finset (Sample p)) (pairs : Finset (ℤ × ℤ))
    (off : ∀ w ∈ S, w.2 ≠ base ref w)
    (cover : ∀ w ∈ S, (j ref w,i ref w) ∈ pairs) :
    S.card ≤ ∑ t ∈ pairs, (K p t.1 t.2).natAbs.divisors.card := by
  let f := fun w : Sample p => (j ref w,i ref w)
  have maps : (S : Set (Sample p)).MapsTo f pairs := fun _ h => cover _ h
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_le_sum
  intro t _
  apply pairBound ref
  · intro w hw
    exact off _ (Finset.mem_filter.mp hw).1
  · intro w hw
    have e : (j ref w,i ref w) = (t.1,t.2) := (Finset.mem_filter.mp hw).2
    exact Prod.mk.inj e

/-- Choose the anchor within the supplied sample whenever possible. -/
noncomputable def localRef (S : Finset (Sample p)) : Anchor p := by
  classical
  exact fun a h => if e : ∃ x : Point p a, (⟨a,x⟩ : Sample p) ∈ S then
    Classical.choose e else Classical.choice h

theorem localRefMem {S : Finset (Sample p)} {w : Sample p} (hw : w ∈ S) :
    (⟨w.1,base (localRef S) w⟩ : Sample p) ∈ S := by
  obtain ⟨a,x⟩ := w
  have e : ∃ y : Point p a, (⟨a,y⟩ : Sample p) ∈ S := ⟨x,hw⟩
  simp only [base,localRef,dif_pos e]
  exact Classical.choose_spec e

theorem totalBound (S : Finset (Sample p)) (pairs : Finset (ℤ × ℤ))
    (cover : ∀ w ∈ S, (j ref w,i ref w) ∈ pairs) :
    S.card ≤ (S.image Sigma.fst).card +
      ∑ t ∈ pairs, (K p t.1 t.2).natAbs.divisors.card := by
  classical
  let main := fun w : Sample p => w.2 = base ref w
  have anchors : (S.filter main).card ≤ (S.image Sigma.fst).card := by
    apply Finset.card_le_card_of_injOn (fun w : Sample p => w.1)
    · intro w hw
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hw).1
    · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy he
      change a = b at he
      subst b
      have xeq : x = ref a ⟨x⟩ := (Finset.mem_filter.mp hx).2
      have yeq : y = ref a ⟨x⟩ := (Finset.mem_filter.mp hy).2
      rw [xeq,yeq]
  have rest := sumBound ref (S.filter (fun w => ¬main w)) pairs
    (fun _ hw => (Finset.mem_filter.mp hw).2)
    (fun _ hw => cover _ (Finset.mem_filter.mp hw).1)
  exact (Finset.card_filter_add_card_filter_not (s := S) main).symm.le.trans
    (Nat.add_le_add anchors rest)

/-- A finite estimate on the whole interval. It includes the anchors,
chosen from the sample, and makes the two rounding operations explicit. -/
theorem intervalSum (S : Finset (Sample p)) {A T U : ℕ} (ha : 0 < A) (ht : 0 < T)
    (region : ∀ w ∈ S, A ≤ w.1 ∧ T ≤ w.2.q ∧ w.2.q ≤ U) :
    let R := ((U : ℤ)-T)/(4*A)
    let H := ((p : ℤ)+T)/(4*T)
    S.card ≤ (S.image Sigma.fst).card +
      ∑ t ∈ (Finset.Icc (-R) R) ×ˢ (Finset.Icc (-H) H),
        (K p t.1 t.2).natAbs.divisors.card := by
  apply totalBound (localRef S)
  intro w hw
  obtain ⟨big,lo,hi⟩ := region w hw
  have ht' : T ≤ (base (localRef S) w).q ∧ (base (localRef S) w).q ≤ U :=
    (region _ (localRefMem hw)).2
  have first := boundJInterval w.2 (base (localRef S) w) lo ht'.1 hi ht'.2
  have second := boundIInterval w.2 (base (localRef S) w) ht lo ht'.1
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  constructor
  · apply abs_le.mp
    apply (Int.le_ediv_iff_mul_le (show 0 < 4*(A : ℤ) by positivity)).mpr
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast big : (A : ℤ) ≤ w.1) (by decide : (0:ℤ) ≤ 4))
      (abs_nonneg _)) first
  · apply abs_le.mp
    apply (Int.le_ediv_iff_mul_le (show 0 < 4*(T : ℤ) by positivity)).mpr
    rw [mul_comm]
    exact second

end Sample

end ErdosStraus.AnchorDifference
