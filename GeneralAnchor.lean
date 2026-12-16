import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differences for general three-term parameters

Only the indicated coprimality conditions are needed below. In the
application A, B and D are divisors of n and m is coprime to n.
The case of equal weighted sums is treated separately.
-/

namespace ErdosStraus.GeneralAnchor

structure Data where
  m : ℕ
  A : ℕ
  B : ℕ
  D : ℕ
  posM : 0 < m
  posA : 0 < A
  posB : 0 < B
  posD : 0 < D
  unit : m.Coprime B

def Data.d (r : Data) := Nat.gcd r.A r.B
def Data.e (r : Data) := Nat.gcd r.B r.D

structure Point (r : Data) (a : ℕ) where
  b : ℕ
  c : ℕ
  f : ℕ
  Q : ℕ
  T : ℕ
  posQ : 0 < Q
  posT : 0 < T
  rowQ : Q+r.A = r.m*a*c*f
  rowT : T+r.D = r.m*a*b*c
  prod : Q*T = r.A*r.D + r.m*r.B*c*a^2
  aA : a.Coprime r.A
  aD : a.Coprime r.D
  bB : b.Coprime r.B
  fB : f.Coprime r.B

variable {r : Data} {a : ℕ} (x y : Point r a)

namespace Point

include x

theorem posMac : 0 < r.m*a*x.c := Nat.pos_of_mul_pos_right
  (show 0 < r.m*a*x.c*x.f by rw [← x.rowQ]; have := x.posQ; omega)
theorem posScale : 0 < r.m*a := Nat.pos_of_mul_pos_right x.posMac
theorem posA : 0 < a := Nat.pos_of_mul_pos_left x.posScale
theorem posC : 0 < x.c := Nat.pos_of_mul_pos_left x.posMac

theorem equationQ : x.Q*x.b = r.B*a+r.D*x.f := by
  apply Nat.eq_of_mul_eq_mul_left x.posMac
  calc
    _ = x.Q*(r.m*a*x.b*x.c) := by ring
    _ = x.Q*x.T+r.D*x.Q := by rw [← x.rowT]; ring
    _ = r.m*r.B*x.c*a^2+r.D*(x.Q+r.A) := by rw [x.prod]; ring
    _ = _ := by rw [x.rowQ]; ring

theorem equationT : x.T*x.f = r.A*x.b+r.B*a := by
  apply Nat.eq_of_mul_eq_mul_left x.posMac
  calc
    _ = x.T*(r.m*a*x.c*x.f) := by ring
    _ = x.Q*x.T+r.A*x.T := by rw [← x.rowQ]; ring
    _ = r.m*r.B*x.c*a^2+r.A*(x.T+r.D) := by rw [x.prod]; ring
    _ = _ := by rw [x.rowT]; ring

theorem dividesQ : r.e ∣ x.Q := by
  have eb : r.e ∣ r.B := Nat.gcd_dvd_left _ _
  have ed : r.e ∣ r.D := Nat.gcd_dvd_right _ _
  apply (x.bB.symm.of_dvd_left eb).dvd_of_dvd_mul_right
  rw [x.equationQ]
  exact dvd_add (dvd_mul_of_dvd_left eb _) (dvd_mul_of_dvd_left ed _)

theorem dividesT : r.d ∣ x.T := by
  have da : r.d ∣ r.A := Nat.gcd_dvd_left _ _
  have db : r.d ∣ r.B := Nat.gcd_dvd_right _ _
  apply (x.fB.symm.of_dvd_left db).dvd_of_dvd_mul_right
  rw [x.equationT]
  exact dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left db _)

theorem unitQ : r.e.Coprime (r.m*a) :=
  (r.unit.symm.of_dvd_left (Nat.gcd_dvd_left r.B r.D)).mul_right
    (x.aD.symm.of_dvd_left (Nat.gcd_dvd_right r.B r.D))

theorem unitT : r.d.Coprime (r.m*a) :=
  (r.unit.symm.of_dvd_left (Nat.gcd_dvd_right r.A r.B)).mul_right
    (x.aA.symm.of_dvd_left (Nat.gcd_dvd_left r.A r.B))

theorem extQT (hq : x.Q = y.Q) (ht : x.T = y.T) : x = y := by
  have hc : x.c = y.c := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < r.m*r.B*a^2 by
      have := r.posM; have := r.posB; have := x.posA; positivity)
    have e := x.prod
    rw [hq,ht,y.prod] at e
    linarith only [e]
  have hf : x.f = y.f := by
    apply Nat.eq_of_mul_eq_mul_left x.posMac
    rw [← x.rowQ,hq,hc,← y.rowQ]
  have hb : x.b = y.b := by
    apply Nat.eq_of_mul_eq_mul_left x.posMac
    rw [show r.m*a*x.c*x.b = r.m*a*x.b*x.c by ring,← x.rowT,ht,hc,
      show r.m*a*y.c*y.b = r.m*a*y.b*y.c by ring,← y.rowT]
  cases x
  cases y
  simp_all only

end Point

private theorem diff {s l x y A U V : ℕ}
    (unit : l.Coprime s) (dx : l ∣ x) (dy : l ∣ y)
    (ex : x+A = s*U) (ey : y+A = s*V) :
    (x : ℤ)-y = s*(l : ℤ)*(((x : ℤ)-y)/(s*(l : ℤ))) := by
  have cop : IsCoprime (l : ℤ) (s : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]
    exact unit
  have e : (x : ℤ)-y = s*((U : ℤ)-V) := by
    have u : (x : ℤ)+A = s*(U : ℤ) := by exact_mod_cast ex
    have v : (y : ℤ)+A = s*(V : ℤ) := by exact_mod_cast ey
    linear_combination u-v
  have dv : (l : ℤ) ∣ (U : ℤ)-V := by
    apply cop.dvd_of_dvd_mul_left
    rw [← e]
    exact dvd_sub (Int.ofNat_dvd.mpr dx) (Int.ofNat_dvd.mpr dy)
  apply Eq.symm
  apply Int.mul_ediv_cancel'
  rw [e]
  exact mul_dvd_mul_left _ dv

def J : ℤ := ((x.Q : ℤ)-y.Q)/((r.m : ℤ)*a*r.e)
def I : ℤ := ((x.T : ℤ)-y.T)/((r.m : ℤ)*a*r.d)

theorem shiftQ : (x.Q : ℤ)-y.Q = (r.m : ℤ)*a*r.e*J x y := by
  have eq (s : Point r a) : s.Q+r.A = r.m*a*(s.c*s.f) := by rw [s.rowQ]; ring
  simpa [J] using diff x.unitQ x.dividesQ y.dividesQ (eq x) (eq y)

theorem shiftT : (x.T : ℤ)-y.T = (r.m : ℤ)*a*r.d*I x y := by
  have eq (s : Point r a) : s.T+r.D = r.m*a*(s.b*s.c) := by rw [s.rowT]; ring
  simpa [I] using diff x.unitT x.dividesT y.dividesT (eq x) (eq y)


def line : ℕ := r.A*x.T+r.D*x.Q

def K (s : Data) (j i : ℤ) : ℤ := (s.A : ℤ)*s.d*i+(s.D : ℤ)*s.e*j

private theorem prodEq (z : Point r a) :
    (z.Q : ℤ)*z.T = (r.A : ℤ)*r.D + (r.m : ℤ)*r.B*z.c*(a : ℤ)^2 := by
  exact_mod_cast z.prod

theorem mixed :
    (r.e : ℤ)*J x y*x.T+(r.d : ℤ)*I x y*y.Q =
      (r.B : ℤ)*a*((x.c : ℤ)-y.c) := by
  apply mul_left_cancel₀ (show (r.m : ℤ)*a ≠ 0 by
    have := r.posM; have := x.posA; positivity)
  linear_combination prodEq x - prodEq y -
    (x.T : ℤ)*shiftQ x y - (y.Q : ℤ)*shiftT x y

/-- The two differences satisfy the required divisibility condition. -/
theorem dividesK : (a : ℤ) ∣ K r (J x y) (I x y) := by
  have eq : (y.Q : ℤ)+r.A = (r.m : ℤ)*a*y.c*y.f := by exact_mod_cast y.rowQ
  have et : (x.T : ℤ)+r.D = (r.m : ℤ)*a*x.b*x.c := by exact_mod_cast x.rowT
  refine ⟨(r.m : ℤ)*y.c*y.f*r.d*I x y+(r.m : ℤ)*x.b*x.c*r.e*J x y -
    (r.B : ℤ)*((x.c : ℤ)-y.c),?_⟩
  unfold K
  linear_combination (r.d : ℤ)*I x y*eq + (r.e : ℤ)*J x y*et - mixed x y

theorem lineDifference :
    (line x : ℤ)-line y = (r.m : ℤ)*a*K r (J x y) (I x y) := by
  unfold line K
  push_cast
  linear_combination (r.A : ℤ)*shiftT x y + (r.D : ℤ)*shiftQ x y

theorem exceptionalIff : K r (J x y) (I x y) = 0 ↔ line x = line y := by
  have e := lineDifference x y
  constructor
  · intro hz
    rw [hz,mul_zero] at e
    omega
  · intro eq
    rw [eq,sub_self] at e
    have pos : 0 < (r.m : ℤ)*a := by exact_mod_cast x.posScale
    exact (mul_eq_zero.mp e.symm).resolve_left pos.ne'

/-- The first two equations show divisibility by c even after
the full common factor m a squared has been removed. -/
theorem lineDivisor : r.m*a^2*x.c ∣ line x+2*r.A*r.D := by
  have he : line x+2*r.A*r.D+(r.m*a^2*x.c)*r.B =
      (x.Q+r.A)*(x.T+r.D) := by
    unfold line
    linarith only [x.prod]
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (r.m*a^2*x.c) r.B)).mpr
  rw [he,x.rowQ,x.rowT]
  exact ⟨r.m*x.b*x.c*x.f,by ring⟩

theorem lineQuotient :
    x.c ∣ (line x+2*r.A*r.D)/(r.m*a^2) := by
  have pos : 0 < r.m*a^2 := by have := r.posM; have := x.posA; positivity
  obtain ⟨k,hk⟩ := lineDivisor x
  rw [mul_assoc (r.m*a^2) x.c k] at hk
  exact ⟨k,Nat.div_eq_of_eq_mul_right pos hk⟩

theorem exceptionalDivisor (same : K r (J x y) (I x y) = 0) :
    x.c ∣ (line y+2*r.A*r.D)/(r.m*a^2) := by
  rw [← (exceptionalIff x y).mp same]
  exact lineQuotient x

/-- At the same weighted sum and c there are only two possible
orientations of the two roots. -/
theorem equalOrSwap (same : line x = line y) (eq : x.c = y.c) :
    x = y ∨ (r.D*x.Q = r.A*y.T ∧ r.A*x.T = r.D*y.Q) := by
  have h : x.Q*x.T = y.Q*y.T := by rw [x.prod,y.prod,eq]
  have s : r.A*x.T+r.D*x.Q = r.A*y.T+r.D*y.Q := same
  have zero : ((r.D : ℤ)*x.Q-r.D*y.Q)*((r.D : ℤ)*x.Q-r.A*y.T) = 0 := by
    have e₁ : (x.Q : ℤ)*x.T = (y.Q : ℤ)*y.T := by exact_mod_cast h
    have e₂ : (r.A : ℤ)*x.T+r.D*x.Q = (r.A : ℤ)*y.T+r.D*y.Q := by exact_mod_cast s
    linear_combination (r.D : ℤ)*x.Q*e₂ - (r.A : ℤ)*r.D*e₁
  rcases mul_eq_zero.mp zero with hq | ht
  · have qeq : r.D*x.Q = r.D*y.Q := by exact_mod_cast sub_eq_zero.mp hq
    have teq : r.A*x.T = r.A*y.T := by omega
    exact Or.inl (x.extQT y (Nat.eq_of_mul_eq_mul_left r.posD qeq)
      (Nat.eq_of_mul_eq_mul_left r.posA teq))
  · have cross : r.D*x.Q = r.A*y.T := by exact_mod_cast sub_eq_zero.mp ht
    exact Or.inr ⟨cross,by omega⟩


/-- One orientation bit suffices on a fixed weighted sum. -/
def orientation : Bool := decide (r.D*x.Q ≤ r.A*x.T)

theorem sameOrientation (same : line x = line y) (eq : x.c = y.c)
    (agree : orientation x = orientation y) : x = y := by
  rcases equalOrSwap x y same eq with e | ⟨h,k⟩
  · exact e
  · have iff : r.D*x.Q ≤ r.A*x.T ↔ r.D*y.Q ≤ r.A*y.T := by
      simpa only [orientation,decide_eq_decide] using agree
    have hq : r.D*x.Q = r.D*y.Q := by omega
    have ht : r.A*x.T = r.A*y.T := by omega
    exact x.extQT y (Nat.eq_of_mul_eq_mul_left r.posD hq)
      (Nat.eq_of_mul_eq_mul_left r.posA ht)

/-- A complete finite bound for one exceptional line. -/
theorem lineCount (S : Finset (Point r a)) (b : ℕ) (same : ∀ x ∈ S, line x = b) :
    S.card ≤ 2*((b+2*r.A*r.D)/(r.m*a^2)).divisors.card := by
  let N := (b+2*r.A*r.D)/(r.m*a^2)
  have hcard : S.card ≤ (N.divisors ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun z : Point r a => (z.c,orientation z))
    · intro z hz
      apply Finset.mem_product.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨?_,?_⟩,Finset.mem_univ _⟩
      · unfold N
        rw [← same z hz]
        exact lineQuotient z
      · have p : 0 < line z+2*r.A*r.D := by have := r.posA; have := r.posD; positivity
        have dv : r.m*a^2 ∣ line z+2*r.A*r.D :=
          dvd_trans (Nat.dvd_mul_right _ _) (lineDivisor z)
        unfold N
        rw [← same z hz]
        exact (Nat.div_pos (Nat.le_of_dvd p dv)
          (by have := r.posM; have := z.posA; positivity)).ne'
    · intro w hw z hz e
      exact sameOrientation w z ((same w hw).trans (same z hz).symm)
        (Prod.mk.inj e).1 (Prod.mk.inj e).2
  simpa [N,mul_comm] using hcard

/-- An anchor can be chosen using just three linear congruences.
There is no assumption that it arises from a solution. -/
structure Reference (s : Data) (a : ℕ) where
  Q : ℕ
  T : ℕ
  shiftQ : s.m*a ∣ Q+s.A
  shiftT : s.m*a ∣ T+s.D
  multipleQ : s.e ∣ Q
  multipleT : s.d ∣ T
  linear : s.m*a^2 ∣ s.A*T+s.D*Q+2*s.A*s.D

def Point.reference : Reference r a where
  Q := x.Q
  T := x.T
  shiftQ := ⟨x.c*x.f,by rw [x.rowQ]; ring⟩
  shiftT := ⟨x.b*x.c,by rw [x.rowT]; ring⟩
  multipleQ := x.dividesQ
  multipleT := x.dividesT
  linear := dvd_trans (Nat.dvd_mul_right _ x.c) (lineDivisor x)

namespace Reference

variable (z : Reference r a)

def value : ℕ := r.A*z.T+r.D*z.Q
def j : ℤ := ((x.Q : ℤ)-z.Q)/((r.m : ℤ)*a*r.e)
def i : ℤ := ((x.T : ℤ)-z.T)/((r.m : ℤ)*a*r.d)

theorem exactQ : (x.Q : ℤ)-z.Q = (r.m : ℤ)*a*r.e*j x z := by
  obtain ⟨n,en⟩ := z.shiftQ
  have e : x.Q+r.A = r.m*a*(x.c*x.f) := by rw [x.rowQ]; ring
  simpa [j] using diff x.unitQ x.dividesQ z.multipleQ e en

theorem exactT : (x.T : ℤ)-z.T = (r.m : ℤ)*a*r.d*i x z := by
  obtain ⟨n,en⟩ := z.shiftT
  have e : x.T+r.D = r.m*a*(x.b*x.c) := by rw [x.rowT]; ring
  simpa [i] using diff x.unitT x.dividesT z.multipleT e en

theorem difference :
    (line x : ℤ)-z.value = (r.m : ℤ)*a*K r (j x z) (i x z) := by
  unfold line value K
  push_cast
  linear_combination (r.A : ℤ)*exactT x z + (r.D : ℤ)*exactQ x z

theorem divides : (a : ℤ) ∣ K r (j x z) (i x z) := by
  have h₁ : r.m*a^2 ∣ line x+2*r.A*r.D :=
    dvd_trans (Nat.dvd_mul_right _ x.c) (lineDivisor x)
  have h₂ : r.m*a^2 ∣ z.value+2*r.A*r.D := z.linear
  have dv := dvd_sub (Int.ofNat_dvd.mpr h₁) (Int.ofNat_dvd.mpr h₂)
  push_cast at dv
  rw [add_sub_add_right_eq_sub,difference,
    show (r.m : ℤ)*(a : ℤ)^2 = (r.m : ℤ)*a*a by ring] at dv
  exact (mul_dvd_mul_iff_left (show (r.m : ℤ)*a ≠ 0 by
    have := x.posA; have := r.posM; positivity)).mp dv

theorem exceptional : K r (j x z) (i x z) = 0 ↔ line x = z.value := by
  have eq := difference x z
  constructor
  · intro hz
    rw [hz,mul_zero] at eq
    omega
  · intro e
    rw [e,sub_self] at eq
    have pos : 0 < (r.m : ℤ)*a := by exact_mod_cast x.posScale
    exact (mul_eq_zero.mp eq.symm).resolve_left pos.ne'

theorem injective : Function.Injective (fun w : Point r a => (j w z,i w z)) := by
  intro w v e
  obtain ⟨hj,hi⟩ := Prod.mk.inj e
  have eq := exactQ w z
  have et := exactT w z
  rw [hj,← exactQ] at eq
  rw [hi,← exactT] at et
  exact w.extQT v (by omega) (by omega)

end Reference


/-- Within a common box the two side lengths bound the differences. -/
theorem Reference.bounds (z : Reference r a) {q₀ q₁ t₀ t₁ : ℕ}
    (hq : q₀ ≤ x.Q ∧ x.Q ≤ q₁) (hq' : q₀ ≤ z.Q ∧ z.Q ≤ q₁)
    (ht : t₀ ≤ x.T ∧ x.T ≤ t₁) (ht' : t₀ ≤ z.T ∧ z.T ≤ t₁) :
    (r.m : ℤ)*a*r.e*|Reference.j x z| ≤ (q₁ : ℤ)-q₀ ∧
    (r.m : ℤ)*a*r.d*|Reference.i x z| ≤ (t₁ : ℤ)-t₀ := by
  have bound {s l u v b : ℕ} {k : ℤ} (eq : (u : ℤ)-v = (r.m : ℤ)*a*s*k)
      (hu : l ≤ u ∧ u ≤ b) (hv : l ≤ v ∧ v ≤ b) :
      (r.m : ℤ)*a*s*|k| ≤ (b : ℤ)-l := by
    have e := congrArg (fun i : ℤ => |i|) eq
    change |(u : ℤ)-v| = |(r.m : ℤ)*a*s*k| at e
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (r.m : ℤ)*a*s by positivity)] at e
    rw [← e,abs_le]
    omega
  exact ⟨bound (Reference.exactQ x z) hq hq',bound (Reference.exactT x z) ht ht'⟩

/-- Only require a reference when the linear conditions are feasible. -/
abbrev Family (r : Data) := ∀ a : ℕ, Nonempty (Reference r a) → Reference r a
abbrev Sample (r : Data) := Σ a : ℕ, Point r a

namespace Sample

variable (ref : Family r)

def base (w : Sample r) : Reference r w.1 := ref w.1 ⟨w.2.reference⟩
def j (w : Sample r) := Reference.j w.2 (base ref w)
def i (w : Sample r) := Reference.i w.2 (base ref w)

theorem injective : Function.Injective (fun w : Sample r => (w.1,j ref w,i ref w)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  obtain ⟨eq,e⟩ := Prod.mk.inj h
  change a = b at eq
  subst b
  have same : x = y := Reference.injective (ref a ⟨x.reference⟩) e
  rw [same]

/-- Every nonexceptional difference has at most tau of its absolute
linear form many samples, including variation of the parameter a. -/
theorem pairBound (S : Finset (Sample r)) (j₀ i₀ : ℤ)
    (off : ∀ w ∈ S, line w.2 ≠ (base ref w).value)
    (constant : ∀ w ∈ S, j ref w = j₀ ∧ i ref w = i₀) :
    S.card ≤ (K r j₀ i₀).natAbs.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun w : Sample r => w.1)
  · intro w hw
    change w.1 ∈ (K r j₀ i₀).natAbs.divisors
    rw [Nat.mem_divisors,← (constant w hw).1,← (constant w hw).2]
    have dv := Int.natAbs_dvd_natAbs.mpr (Reference.divides w.2 (base ref w))
    exact ⟨by simpa [j,i] using dv,Int.natAbs_ne_zero.mpr
      (mt (Reference.exceptional w.2 (base ref w)).mp (off w hw))⟩
  · intro w hw v hv e
    apply injective ref
    exact Prod.ext e (Prod.ext ((constant w hw).1.trans (constant v hv).1.symm)
      ((constant w hw).2.trans (constant v hv).2.symm))

theorem sumBound (S : Finset (Sample r)) (pairs : Finset (ℤ × ℤ))
    (off : ∀ w ∈ S, line w.2 ≠ (base ref w).value)
    (cover : ∀ w ∈ S, (j ref w,i ref w) ∈ pairs) :
    S.card ≤ ∑ t ∈ pairs, (K r t.1 t.2).natAbs.divisors.card := by
  let f := fun w : Sample r => (j ref w,i ref w)
  have maps : (S : Set (Sample r)).MapsTo f pairs := fun _ h => cover _ h
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_le_sum
  intro t _
  apply pairBound ref
  · intro w hw
    exact off _ (Finset.mem_filter.mp hw).1
  · intro w hw
    have e : (j ref w,i ref w) = (t.1,t.2) := (Finset.mem_filter.mp hw).2
    exact Prod.mk.inj e

end Sample

/-- Choose a feasible point of a linear box if it exists. No solution
parameters, factorization, or product equation enter the choice. -/
noncomputable def boxFamily (r : Data) (q₀ q₁ t₀ t₁ : ℕ) : Family r := by
  classical
  exact fun a h => if e : ∃ z : Reference r a,
      (q₀ ≤ z.Q ∧ z.Q ≤ q₁) ∧ (t₀ ≤ z.T ∧ z.T ≤ t₁) then
    Classical.choose e else Classical.choice h

theorem boxBounds {q₀ q₁ t₀ t₁ : ℕ}
    (hq : q₀ ≤ x.Q ∧ x.Q ≤ q₁) (ht : t₀ ≤ x.T ∧ x.T ≤ t₁) :
    let z := boxFamily r q₀ q₁ t₀ t₁ a ⟨x.reference⟩
    (r.m : ℤ)*a*r.e*|Reference.j x z| ≤ (q₁ : ℤ)-q₀ ∧
    (r.m : ℤ)*a*r.d*|Reference.i x z| ≤ (t₁ : ℤ)-t₀ := by
  classical
  have ex : ∃ z : Reference r a, (q₀ ≤ z.Q ∧ z.Q ≤ q₁) ∧
      (t₀ ≤ z.T ∧ z.T ≤ t₁) := ⟨x.reference,hq,ht⟩
  have spec := Classical.choose_spec ex
  simp only [boxFamily,dif_pos ex]
  exact Reference.bounds x _ hq spec.1 ht spec.2


/-- H may depend on a. Only Q is restricted to a dyadic interval. -/
def height (r : Data) (a U Y : ℕ) := (2*r.m^2*r.d*r.e*a^2*Y)/U

noncomputable def stripFamily (r : Data) (U Y : ℕ) : Family r :=
  fun a h => boxFamily r U (2*U) 0 (height r a U Y) a h

theorem stripBounds {U Y : ℕ}
    (hq : U ≤ x.Q ∧ x.Q < 2*U) (ht : x.T ≤ height r a U Y) :
    let z := stripFamily r U Y a ⟨x.reference⟩
    r.m*a*r.e*(Reference.j x z).natAbs ≤ U ∧
    r.m*a*r.d*(Reference.i x z).natAbs ≤ height r a U Y := by
  let z := stripFamily r U Y a ⟨x.reference⟩
  have e := boxBounds x ⟨hq.1,hq.2.le⟩ ⟨Nat.zero_le _,ht⟩
  have bq : (r.m : ℤ)*a*r.e*|Reference.j x z| ≤ (U : ℤ) := by
    have h : (r.m : ℤ)*a*r.e*|Reference.j x z| ≤ (↑(2*U) : ℤ)-U := e.1
    omega
  have bt : (r.m : ℤ)*a*r.d*|Reference.i x z| ≤ (height r a U Y : ℤ) := by
    simpa only [z,stripFamily,Nat.cast_zero,sub_zero] using e.2
  rw [← Int.natCast_natAbs] at bq bt
  exact ⟨by exact_mod_cast bq,by exact_mod_cast bt⟩

/-- The nondegenerate strips fit inside a single hyperbolic region
independent of the parameter a. -/
theorem stripProduct {U Y : ℕ}
    (hq : U ≤ x.Q ∧ x.Q < 2*U) (ht : x.T ≤ height r a U Y)
    (longQ : r.m*a*r.e ≤ U) (longT : r.m*a*r.d ≤ height r a U Y) :
    let z := stripFamily r U Y a ⟨x.reference⟩
    ((Reference.i x z).natAbs+1)*((Reference.j x z).natAbs+1) ≤ 8*Y := by
  let z := stripFamily r U Y a ⟨x.reference⟩
  let H := height r a U Y
  let w := (Reference.i x z).natAbs
  let v := (Reference.j x z).natAbs
  have q : r.m*a*r.e*v ≤ U := (stripBounds x hq ht).1
  have t : r.m*a*r.d*w ≤ H := (stripBounds x hq ht).2
  have h₁ : r.m*a*r.e*(v+1) ≤ 2*U := by rw [mul_add,mul_one]; omega
  have h₂ : r.m*a*r.d*(w+1) ≤ 2*H := by rw [mul_add,mul_one]; omega
  have area : H*U ≤ 2*r.m^2*r.d*r.e*a^2*Y := Nat.div_mul_le_self _ _
  have ed : 0 < r.d := Nat.pos_of_dvd_of_pos x.dividesT x.posT
  have ee : 0 < r.e := Nat.pos_of_dvd_of_pos x.dividesQ x.posQ
  have pos : 0 < r.m^2*r.d*r.e*a^2 := by have := x.posA; have := r.posM; positivity
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = r.m*a*r.d*(w+1)*(r.m*a*r.e*(v+1)) := by unfold w v z; ring
    _ ≤ 2*H*(2*U) := Nat.mul_le_mul h₂ h₁
    _ = 4*(H*U) := by ring
    _ ≤ 4*(2*r.m^2*r.d*r.e*a^2*Y) := Nat.mul_le_mul_left _ area
    _ = _ := by ring

/-- A strip narrower than a step forces a single value in that coordinate. -/
theorem stripShort {U Y : ℕ}
    (hq : U ≤ x.Q ∧ x.Q < 2*U) (ht : x.T ≤ height r a U Y) :
    let z := stripFamily r U Y a ⟨x.reference⟩
    (U < r.m*a*r.e → x.Q = z.Q) ∧
    (height r a U Y < r.m*a*r.d → x.T = z.T) := by
  let z := stripFamily r U Y a ⟨x.reference⟩
  constructor
  · intro small
    have zero : Reference.j x z = 0 := by
      by_contra ne
      have hn := Int.natAbs_pos.mpr ne
      have e := Nat.mul_le_mul_left (r.m*a*r.e) (show 1 ≤ (Reference.j x z).natAbs from hn)
      rw [mul_one] at e
      exact small.not_ge (e.trans (stripBounds x hq ht).1)
    have e := Reference.exactQ x z
    rw [zero,mul_zero] at e
    change x.Q = z.Q
    omega
  · intro small
    have zero : Reference.i x z = 0 := by
      by_contra ne
      have hn := Int.natAbs_pos.mpr ne
      have e := Nat.mul_le_mul_left (r.m*a*r.d) (show 1 ≤ (Reference.i x z).natAbs from hn)
      rw [mul_one] at e
      exact small.not_ge (e.trans (stripBounds x hq ht).2)
    have e := Reference.exactT x z
    rw [zero,mul_zero] at e
    change x.T = z.T
    omega


/-- When Q is fixed, c determines T through the product equation. -/
theorem fixedQCount (S : Finset (Point r a)) (q : ℕ) (same : ∀ x ∈ S, x.Q = q) :
    S.card ≤ ((q+r.A)/(r.m*a)).divisors.card := by
  apply Finset.card_le_card_of_injOn (fun z : Point r a => z.c)
  · intro w hw
    change w.c ∈ ((q+r.A)/(r.m*a)).divisors
    have e : (q+r.A)/(r.m*a) = w.c*w.f := by
      apply Nat.div_eq_of_eq_mul_right w.posScale
      rw [← same w hw,w.rowQ]
      ring
    have hf := Nat.pos_of_mul_pos_left
      (show 0 < r.m*a*w.c*w.f by rw [← w.rowQ]; have := w.posQ; omega)
    rw [e]
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right _ _,(Nat.mul_pos w.posC hf).ne'⟩
  · intro w hw z hz eq
    change w.c = z.c at eq
    have hq := (same w hw).trans (same z hz).symm
    apply w.extQT z hq
    apply Nat.eq_of_mul_eq_mul_left w.posQ
    rw [w.prod,eq,hq,← z.prod]

/-- When T is fixed, c determines Q through the product equation. -/
theorem fixedTCount (S : Finset (Point r a)) (t : ℕ) (same : ∀ x ∈ S, x.T = t) :
    S.card ≤ ((t+r.D)/(r.m*a)).divisors.card := by
  apply Finset.card_le_card_of_injOn (fun z : Point r a => z.c)
  · intro w hw
    change w.c ∈ ((t+r.D)/(r.m*a)).divisors
    have e : (t+r.D)/(r.m*a) = w.c*w.b := by
      apply Nat.div_eq_of_eq_mul_right w.posScale
      rw [← same w hw,w.rowT]
      ring
    have hb := Nat.pos_of_mul_pos_left
      (show 0 < r.m*a*w.c*w.b by
        rw [show r.m*a*w.c*w.b = r.m*a*w.b*w.c by ring,← w.rowT]
        have := w.posT
        omega)
    rw [e]
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right _ _,(Nat.mul_pos w.posC hb).ne'⟩
  · intro w hw z hz eq
    change w.c = z.c at eq
    have ht := (same w hw).trans (same z hz).symm
    refine w.extQT z ?_ ht
    apply Nat.eq_of_mul_eq_mul_right w.posT
    rw [w.prod,eq,ht,← z.prod]

end ErdosStraus.GeneralAnchor
