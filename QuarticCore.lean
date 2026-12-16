import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An exact quartic norm and its reduction to a quadratic norm

The polynomial identities work over any commutative ring. The final
sections use integer divisibility and residue classes. Existence of a
short lattice vector is not assumed or proved here.
-/

namespace ErdosStraus.QuarticCore

section Polynomial

variable {R : Type*} [CommRing R]

def f (t : R) : R := t^4 - 4*t^2 + 2
def z (t : R) : R := t^2 - 2
def conjugate (t : R) : R := t^3 - 3*t

def g (a b c d t : R) : R :=
  a + b*t + c*(t^2-2) + d*(t^3-3*t)

def X (a b c d : R) : R := a^2 + 2*c^2 - 2*b^2 - 2*d^2
def Y (a b c d : R) : R := 2*a*c - b^2 - 2*b*d + d^2
def N (a b c d : R) : R := X a b c d ^ 2 - 2 * Y a b c d ^ 2

variable (a b c d t : R)

theorem squareIdentity : z t ^ 2 = 2 + f t := by
  unfold z f
  ring

/-- The exact remainder matters when t is only a root modulo B. -/
theorem pairedIdentity :
    g a b c d t * g a b c d (-t) = X a b c d + z t * Y a b c d +
      f t * (c^2-2*b*d-d^2*z t) := by
  unfold g X Y z f
  ring

theorem paired (root : f t = 0) :
    g a b c d t * g a b c d (-t) = X a b c d + z t * Y a b c d := by
  rw [pairedIdentity,root,zero_mul,add_zero]

theorem conjugateZ (root : f t = 0) :
    z (conjugate t) = -z t := by
  calc
    _ = -z t + z t*f t := by unfold z conjugate f; ring
    _ = _ := by rw [root,mul_zero,add_zero]

theorem conjugateRoot (root : f t = 0) : f (conjugate t) = 0 := by
  have eq := squareIdentity (conjugate t)
  rw [conjugateZ t root,neg_sq,squareIdentity,root] at eq
  exact (add_left_cancel eq).symm

/-- A quadratic identity before reducing modulo the quartic polynomial. -/
theorem quadraticIdentity (u v : R) :
    u^2 - 2*v^2 = (u-z t*v)*(u+z t*v) + f t*v^2 := by
  unfold f z
  ring

theorem conjugateProduct (root : f t = 0) :
    (g a b c d t * g a b c d (-t)) *
      (g a b c d (conjugate t) * g a b c d (-(conjugate t))) = N a b c d := by
  rw [paired a b c d t root, paired a b c d _ (conjugateRoot t root),
    conjugateZ t root, N, quadraticIdentity t, root]
  ring

/-- Multiplication by the distinguished root in the chosen basis. -/
theorem thetaIdentity :
    t * g a b c d t = g (2*b) (a+c) (b+d) c t + d * f t := by
  unfold g f
  ring

theorem theta (root : f t = 0) :
    t * g a b c d t = g (2*b) (a+c) (b+d) c t := by
  rw [thetaIdentity,root,mul_zero,add_zero]

theorem unitIdentity :
    (1+t) * g a b c d t = g (a+2*b) (a+b+c) (b+c+d) (c+d) t + d*f t := by
  unfold g f
  ring

theorem unit (root : f t = 0) :
    (1+t) * g a b c d t = g (a+2*b) (a+b+c) (b+c+d) (c+d) t := by
  rw [unitIdentity,root,mul_zero,add_zero]

theorem thetaCoordinates :
    X (2*b) (a+c) (b+d) c = -2*X a b c d - 2*Y a b c d ∧
    Y (2*b) (a+c) (b+d) c = -X a b c d - 2*Y a b c d := by
  unfold X Y
  constructor <;> ring

theorem unitCoordinates :
    X (a+2*b) (a+b+c) (b+c+d) (c+d) = -X a b c d - 2*Y a b c d ∧
    Y (a+2*b) (a+b+c) (b+c+d) (c+d) = -X a b c d - Y a b c d := by
  unfold X Y
  constructor <;> ring

theorem normTheta : N (2*b) (a+c) (b+d) c = 2*N a b c d := by
  obtain ⟨hx,hy⟩ := thetaCoordinates a b c d
  unfold N
  rw [hx,hy]
  ring

theorem normUnit : N (a+2*b) (a+b+c) (b+c+d) (c+d) = -N a b c d := by
  obtain ⟨hx,hy⟩ := unitCoordinates a b c d
  unfold N
  rw [hx,hy]
  ring

theorem thetaValue : N (0 : R) 1 0 0 = 2 := by unfold N X Y; ring
theorem unitValue : N (1 : R) 1 0 0 = -1 := by unfold N X Y; ring

end Polynomial

section Arithmetic

variable {a b c d t B : ℤ}

/-- The modular vanishing conditions imply the linear norm congruence. -/
theorem linearDivides (hf : B ∣ f t) (hg : B ∣ g a b c d t) :
    B ∣ X a b c d + z t * Y a b c d := by
  have h := dvd_mul_of_dvd_left hg (g a b c d (-t))
  rw [pairedIdentity] at h
  exact (dvd_add_left (dvd_mul_of_dvd_left hf _)).mp h

/-- The quotient of the norm by B is an explicit linear combination
of the quadratic coordinates. No lifting to modulus B squared is needed. -/
theorem quotientBezout {u v L : ℤ} (nz : B ≠ 0) (hf : B ∣ f t)
    (lin : B ∣ u+z t*v) (eq : u^2-2*v^2 = B*L) :
    ∃ r s : ℤ, r*u+s*v = L := by
  obtain ⟨l,hl⟩ := hf
  obtain ⟨k,hk⟩ := lin
  refine ⟨k,l*v-k*z t,?_⟩
  apply mul_left_cancel₀ nz
  rw [← eq,quadraticIdentity t,hk,hl]
  ring

/-- This holds for every nonzero signed modulus, including one. -/
theorem primitive (nz : B ≠ 0) (hf : B ∣ f t) (hg : B ∣ g a b c d t)
    (exactNorm : N a b c d = B) : IsCoprime (X a b c d) (Y a b c d) := by
  apply quotientBezout nz hf (linearDivides hf hg)
  rw [mul_one]
  exact exactNorm

theorem gcdOne (nz : B ≠ 0) (hf : B ∣ f t) (hg : B ∣ g a b c d t)
    (exactNorm : N a b c d = B) : Int.gcd (X a b c d) (Y a b c d) = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp (primitive nz hf hg exactNorm)

/-- The second coordinate is already invertible modulo any exact norm. -/
theorem secondUnit {u v : ℤ} (cop : IsCoprime u v) (eq : u^2-2*v^2 = B) :
    IsCoprime v B := by
  have hs : IsCoprime v (B + 2*v*v) := by
    rw [show B + 2*v*v = u^2 by rw [← eq]; ring]
    exact cop.symm.pow_right
  exact hs.of_add_mul_right_right

theorem firstUnit {u v : ℤ} (cop : IsCoprime u v) (eq : u^2-2*v^2 = B)
    (oddB : Odd B) : IsCoprime u B := by
  have two : IsCoprime (2 : ℤ) B := by
    obtain ⟨m,hm⟩ := oddB
    exact ⟨-m,1,by rw [hm]; ring⟩
  have both : IsCoprime (u^2+B*(-1)) B := by
    rw [show u^2+B*(-1) = 2*v^2 by rw [← eq]; ring]
    exact two.mul_left (secondUnit cop eq).pow_left
  exact (IsCoprime.pow_left_iff (by decide : 0 < 2)).mp both.of_add_mul_left_left

end Arithmetic


section Descent

variable {a b c d t B n : ℤ}

private theorem squareParity (w : ℤ) : w^2 % 2 = w % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : w%2 = 0 ∨ w%2 = 1) with e | e <;> rw [e] <;> decide

theorem evenFirst (evenN : (2 : ℤ) ∣ N a b c d) : (2 : ℤ) ∣ a := by
  have h := squareParity (X a b c d)
  have h' := squareParity a
  unfold N X at evenN
  unfold X at h
  omega

/-- An even norm admits an integral preimage under multiplication by theta. -/
theorem divideTheta (eq : N a b c d = 2*n) :
    ∃ i j k l : ℤ, a = 2*j ∧ b = i+k ∧ c = j+l ∧ d = k ∧ N i j k l = n := by
  obtain ⟨j,hj⟩ := evenFirst (show (2 : ℤ) ∣ N a b c d from ⟨n,eq⟩)
  refine ⟨b-d,j,d,c-j,hj,by ring,by ring,rfl,?_⟩
  have h := normTheta (b-d) j d (c-j)
  rw [← hj, sub_add_cancel, add_sub_cancel] at h
  omega

private theorem zeroPreimage (eq : N a b c d = 0) :
    ∃ i j k l : ℤ, a = 2*j ∧ b = i+k ∧ c = j+l ∧ d = k ∧ N i j k l = 0 :=
  divideTheta (n := 0) (by rw [eq,mul_zero])

/-- Four successive preimages force all four coefficients to be even. -/
theorem zeroEven (eq : N a b c d = 0) :
    (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b ∧ (2 : ℤ) ∣ c ∧ (2 : ℤ) ∣ d := by
  obtain ⟨_,_,_,_,a₁,b₁,c₁,d₁,h₁⟩ := zeroPreimage eq
  obtain ⟨_,_,_,_,a₂,b₂,c₂,d₂,h₂⟩ := zeroPreimage h₁
  obtain ⟨_,_,_,_,a₃,b₃,c₃,d₃,h₃⟩ := zeroPreimage h₂
  obtain ⟨_,_,_,_,a₄,b₄,c₄,d₄,_⟩ := zeroPreimage h₃
  omega

theorem twiceNorm (a b c d : ℤ) :
    N (2*a) (2*b) (2*c) (2*d) = 16*N a b c d := by
  unfold N X Y
  ring

/-- Integer descent proves nonvanishing without choosing a real embedding. -/
theorem normZeroIff : N a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro eq
    generalize h : a.natAbs+b.natAbs+c.natAbs+d.natAbs = m
    induction m using Nat.strong_induction_on generalizing a b c d with
    | h m ih =>
      by_cases hz : m = 0
      · omega
      obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩⟩ := zeroEven eq
      rw [twiceNorm] at eq
      have e : N i j k l = 0 := by omega
      have small : i.natAbs+j.natAbs+k.natAbs+l.natAbs < m := by
        simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by decide] at h
        omega
      have key := ih _ small e rfl
      omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    decide

/-- An odd modulus makes theta invertible, including the modulus one. -/
theorem rootUnit (odd : Odd B) (hf : B ∣ f t) : IsCoprime B t := by
  obtain ⟨m,hm⟩ := odd
  obtain ⟨l,hl⟩ := hf
  refine ⟨1-m*l,m*(t^3-4*t),?_⟩
  calc
    _ = B - m*(B*l) + m*(f t - 2) := by unfold f; ring
    _ = 1 := by rw [← hl]; linear_combination hm

/-- A representation with a specified common modular root. -/
def Represents (B t n : ℤ) : Prop := ∃ a b c d : ℤ, B ∣ g a b c d t ∧ N a b c d = n

theorem flipSign (hf : B ∣ f t) (rep : Represents B t n) : Represents B t (-n) := by
  obtain ⟨a,b,c,d,hg,hn⟩ := rep
  refine ⟨a+2*b,a+b+c,b+c+d,c+d,?_,by rw [normUnit,hn]⟩
  have h := dvd_mul_of_dvd_right hg (1+t)
  rw [unitIdentity] at h
  exact (dvd_add_left (dvd_mul_of_dvd_right hf d)).mp h

theorem halve (odd : Odd B) (hf : B ∣ f t) (rep : Represents B t (2*n)) :
    Represents B t n := by
  obtain ⟨a,b,c,d,hg,hn⟩ := rep
  obtain ⟨i,j,k,l,e₁,e₂,e₃,e₄,eq⟩ := divideTheta hn
  rw [e₁,e₂,e₃,e₄] at hg
  refine ⟨i,j,k,l,?_,eq⟩
  apply (rootUnit odd hf).dvd_of_dvd_mul_left
  rw [thetaIdentity]
  exact dvd_add hg (dvd_mul_of_dvd_right hf l)

theorem removeTwos (odd : Odd B) (hf : B ∣ f t) (k : ℕ)
    (rep : Represents B t (2^k*n)) : Represents B t n := by
  induction k with
  | zero => simpa using rep
  | succ k ih =>
    rw [pow_succ',mul_assoc] at rep
    exact ih (halve odd hf rep)

theorem normDivides (hf : B ∣ f t) (hg : B ∣ g a b c d t) :
    B ∣ N a b c d := by
  rw [N,quadraticIdentity t]
  exact dvd_add (dvd_mul_of_dvd_right (linearDivides hf hg) _) (dvd_mul_of_dvd_left hf _)

/-- Any nonzero vector in the congruence lattice with absolute norm
less than three times the modulus yields exact norm B at the same root. -/
theorem normalizeSmall (pos : 0 < B) (odd : Odd B) (hf : B ∣ f t)
    (hg : B ∣ g a b c d t) (nz : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0))
    (small : |N a b c d| < 3*B) : Represents B t B := by
  have ne := mt normZeroIff.mp nz
  obtain ⟨k,hk⟩ := normDivides hf hg
  have rep : Represents B t (B*k) := ⟨a,b,c,d,hg,hk⟩
  rw [hk,abs_lt] at small
  have low : -3 < k := (mul_lt_mul_iff_right₀ pos).mp
    (by rw [show B*(-3) = -(3*B) by ring]; exact small.1)
  have high : k < 3 := (mul_lt_mul_iff_right₀ pos).mp
    (by rw [mul_comm B 3]; exact small.2)
  have kn : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; exact ne hk
  rcases (by omega : k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) with rfl | rfl | rfl | rfl
  · simpa using rep
  · simpa using flipSign hf rep
  · rw [mul_comm B 2] at rep
    exact halve odd hf rep
  · have both := flipSign hf rep
    rw [show -(B*(-2)) = 2*B by ring] at both
    exact halve odd hf both

end Descent


section Height

variable {a b c d : ℤ}

/-- The positive quadratic form defining the coefficient ellipsoid. -/
def H (a b c d : ℤ) : ℤ := a^2+2*(b^2+c^2+d^2)

theorem upperSquares (a b c d : ℤ) :
    H a b c d ^ 2 - N a b c d =
      8*(a^2+2*c^2)*(b^2+d^2)+2*Y a b c d ^ 2 := by
  unfold H N X
  ring

theorem lowerSquares (a b c d : ℤ) :
    H a b c d ^ 2 + N a b c d =
      2*((a^2-2*c^2)^2+2*(b^2-2*b*d-d^2)^2+(2*a*c+b^2+2*b*d-d^2)^2) := by
  unfold H N X Y
  ring

theorem normBound (a b c d : ℤ) : |N a b c d| ≤ H a b c d ^ 2 := by
  have upper : 0 ≤ H a b c d ^ 2 - N a b c d := by
    rw [upperSquares]
    exact add_nonneg (mul_nonneg
      (mul_nonneg (by decide) (add_nonneg (sq_nonneg _) (mul_nonneg (by decide) (sq_nonneg _))))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg (by decide) (sq_nonneg _))
  have lower : 0 ≤ H a b c d ^ 2 + N a b c d := by
    rw [lowerSquares]
    exact mul_nonneg (by decide) (add_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg (by decide) (sq_nonneg _))) (sq_nonneg _))
  rw [abs_le]
  omega

private theorem normShift (a b c d i j k l : ℤ) :
    (16 : ℤ) ∣ N (a+4*i) (b+4*j) (c+4*k) (d+4*l) - N a b c d := by
  let r := a*i+2*i^2+2*c*k+4*k^2-2*b*j-4*j^2-2*d*l-4*l^2
  let s := a*k+c*i+4*i*k-b*j-2*j^2-b*l-d*j-4*j*l+d*l+2*l^2
  have hx : X (a+4*i) (b+4*j) (c+4*k) (d+4*l) = X a b c d+8*r := by
    unfold X r
    ring
  have hy : Y (a+4*i) (b+4*j) (c+4*k) (d+4*l) = Y a b c d+8*s := by
    unfold Y s
    ring
  refine ⟨X a b c d*r+4*r^2-2*Y a b c d*s-8*s^2,?_⟩
  unfold N
  rw [hx,hy]
  ring

private def digit (a : ℤ) : Fin 4 := ⟨(a%4).toNat,by omega⟩

private theorem liftDigit (a : ℤ) :
    ((digit a).val : ℤ)+4*(a/4) = a := by
  simp only [digit]
  omega

set_option maxHeartbeats 600000 in
private theorem residueTable : ∀ a b c d : Fin 4,
    let n := N (a.val : ℤ) b.val c.val d.val
    (2 : ℤ) ∣ n ∨ n%16 = 1 ∨ n%16 = 15 := by decide +kernel

/-- Only the odd norm, after removing powers of two, has this restriction. -/
theorem oddNormResidue (odd : ¬ (2 : ℤ) ∣ N a b c d) :
    N a b c d % 16 = 1 ∨ N a b c d % 16 = 15 := by
  have base := residueTable (digit a) (digit b) (digit c) (digit d)
  have diff := normShift (digit a).val (digit b).val (digit c).val (digit d).val
    (a/4) (b/4) (c/4) (d/4)
  rw [liftDigit,liftDigit,liftDigit,liftDigit] at diff
  omega

end Height


section Normalization

variable {a b c d t B m : ℤ}

private theorem onlyUnits (res : B%16 = 1 ∨ B%16 = 15)
    (low : -15 < m) (high : m < 15) (odd : ¬ (2 : ℤ) ∣ m)
    (rep : Represents B t (B*m)) : m = 1 ∨ m = -1 := by
  obtain ⟨a,b,c,d,_,eq⟩ := rep
  have hn : ¬ (2 : ℤ) ∣ N a b c d := by
    rw [eq, Int.dvd_iff_emod_eq_zero,Int.mul_emod]
    have hb : B%2 = 1 := by omega
    have hm : m%2 = 1 := by omega
    rw [hb,hm]
    decide
  have classes := oddNormResidue hn
  rw [eq, Int.mul_emod] at classes
  rcases res with h | h <;> rw [h] at classes <;> omega

/-- Divide by theta only while the multiplier is even. The congruence
for odd norms applies to the last representation in the descent. -/
theorem reduceMultiplier (odd : Odd B) (hf : B ∣ f t)
    (res : B%16 = 1 ∨ B%16 = 15)
    (low : -15 < m) (high : m < 15) (nz : m ≠ 0)
    (rep : Represents B t (B*m)) : Represents B t B := by
  generalize hs : m.natAbs = k
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases even : (2 : ℤ) ∣ m
    · obtain ⟨w,rfl⟩ := even
      rw [show B*(2*w) = 2*(B*w) by ring] at rep
      simp only [Int.natAbs_mul,show (2 : ℤ).natAbs = 2 by decide] at hs
      refine ih w.natAbs (by omega) ?_ ?_ ?_ (halve odd hf rep) rfl <;> omega
    · rcases onlyUnits res low high even rep with rfl | rfl
      · simpa using rep
      · simpa using flipSign hf rep

/-- A norm bound below 15 B already suffices for these two classes. -/
theorem normalizeWide (pos : 0 < B) (odd : Odd B) (res : B%16 = 1 ∨ B%16 = 15)
    (hf : B ∣ f t) (hg : B ∣ g a b c d t)
    (nz : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) (small : |N a b c d| < 15*B) :
    Represents B t B := by
  have ne := mt normZeroIff.mp nz
  obtain ⟨k,hk⟩ := normDivides hf hg
  rw [hk,abs_lt] at small
  have low : -15 < k := (mul_lt_mul_iff_right₀ pos).mp
    (by rw [show B*(-15) = -(15*B) by ring]; exact small.1)
  have high : k < 15 := (mul_lt_mul_iff_right₀ pos).mp
    (by rw [mul_comm B 15]; exact small.2)
  have kn : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; exact ne hk
  exact reduceMultiplier odd hf res low high kn ⟨a,b,c,d,hg,hk⟩

/-- The ellipsoid form implies the required norm bound. -/
theorem normalizeEllipsoid (pos : 0 < B) (odd : Odd B)
    (res : B%16 = 1 ∨ B%16 = 15)
    (hf : B ∣ f t) (hg : B ∣ g a b c d t)
    (nz : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) (small : H a b c d ^ 2 ≤ 10*B) :
    Represents B t B :=
  normalizeWide pos odd res hf hg nz ((normBound a b c d).trans_lt (by omega))

end Normalization

section ModularRoots

variable {B : ℕ} {t : ZMod B} {a b c d : ℤ}

theorem rootLift [NeZero B] (root : f t = 0) :
    (B : ℤ) ∣ f (t.val : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [f, ZMod.natCast_zmod_val] using root

theorem liftIff [NeZero B] :
    (B : ℤ) ∣ g a b c d (t.val : ℤ) ↔
      g (a : ZMod B) (b : ZMod B) (c : ZMod B) (d : ZMod B) t = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [g]

/-- A root shared modulo B gives primitive quadratic coordinates
whenever the signed norm is exactly B. This also covers B = 1. -/
theorem gcdOfRoot (pos : 0 < B) (root : f t = 0)
    (zero : g (a : ZMod B) (b : ZMod B) (c : ZMod B) (d : ZMod B) t = 0)
    (eq : N a b c d = (B : ℤ)) : Int.gcd (X a b c d) (Y a b c d) = 1 := by
  let _ : NeZero B := ⟨pos.ne'⟩
  exact gcdOne (by omega) (rootLift root) (liftIff.mpr zero) eq

/-- From a nonzero lattice point in the indicated ellipsoid to a
primitive exact norm at the original modular root. -/
theorem exactOfEllipsoid (pos : 0 < B) (res : B%16 = 1 ∨ B%16 = 15)
    (root : f t = 0)
    (zero : g (a : ZMod B) (b : ZMod B) (c : ZMod B) (d : ZMod B) t = 0)
    (nz : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0))
    (small : H a b c d ^ 2 ≤ 10*(B : ℤ)) :
    ∃ i j k l : ℤ, g (i : ZMod B) (j : ZMod B) (k : ZMod B) (l : ZMod B) t = 0 ∧
      N i j k l = (B : ℤ) ∧ Int.gcd (X i j k l) (Y i j k l) = 1 ∧
      Int.gcd (X i j k l) (B : ℤ) = 1 ∧ Int.gcd (Y i j k l) (B : ℤ) = 1 := by
  let _ : NeZero B := ⟨pos.ne'⟩
  have odd : Odd (B : ℤ) := ⟨(B : ℤ)/2,by omega⟩
  have hf := rootLift root
  obtain ⟨i,j,k,l,hg,eq⟩ := normalizeEllipsoid (by omega) odd (by omega)
    hf (liftIff.mpr zero) nz small
  have cop := primitive (by omega) hf hg eq
  exact ⟨i,j,k,l,liftIff.mp hg,eq, Int.isCoprime_iff_gcd_eq_one.mp cop,
    Int.isCoprime_iff_gcd_eq_one.mp (firstUnit cop eq odd),
    Int.isCoprime_iff_gcd_eq_one.mp (secondUnit cop eq)⟩

end ModularRoots

end ErdosStraus.QuarticCore
