import DivisorGrowth
import RatioGluing

/-!
# Lifting divisor ratios from a quotient

The numerator and denominator need only divide the same integer
separately. They may use the same prime more than once between them.
When two blocks are combined, their product must divide the available
integer. No coprimality of the two blocks is required.
-/

namespace ErdosStraus.QuotientHit

open ErdosStraus.Upstream

variable {s p w N B C : ℕ}

/-- A unit residue represented by one actual divisor. -/
def Represented (B : ℕ) (x : (ZMod s)ˣ) : Prop :=
  ∃ a : ℕ, a ∣ B ∧ (a : ZMod s) = (x : ZMod s)

/-- A ratio of two represented units. -/
def Ratio (B : ℕ) (z : (ZMod s)ˣ) : Prop :=
  ∃ x y : (ZMod s)ˣ, Represented B x ∧ Represented B y ∧ x/y = z

/-- Both choices for the fixed first denominator and the corresponding
integer available for the remaining two terms. -/
def Row (p s w N : ℕ) : Prop :=
  (4*w = p+s ∧ N = p*w) ∨ (4*w = p*s+1 ∧ N = w)

variable {x y z t : (ZMod s)ˣ}

theorem representedMul (left : Represented B x) (right : Represented C y) :
    Represented (B*C) (x*y) := by
  obtain ⟨a,da,ha⟩ := left
  obtain ⟨b,db,hb⟩ := right
  exact ⟨a*b,mul_dvd_mul da db,by rw [Nat.cast_mul,ha,hb,Units.val_mul]⟩

theorem ratioMul (left : Ratio B x) (right : Ratio C y) :
    Ratio (B*C) (x*y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := left
  obtain ⟨a,b,ha,hb,rfl⟩ := right
  exact ⟨u*a,v*b,representedMul hu ha,representedMul hv hb,by rw [div_mul_div_comm]⟩

/-- The left block fills H. The right block has to reach the target
only up to multiplication by a member of H. -/
theorem ratioOfCoset (H : Subgroup (ZMod s)ˣ)
    (cover : ∀ h ∈ H, Ratio B h) (right : Ratio C z) (hit : t/z ∈ H) :
    Ratio (B*C) t := by
  simpa only [div_mul_cancel] using ratioMul (cover _ hit) right

/-- Opposite residues give a pair in the original integer, even when
the two blocks do not use all of it. -/
theorem divisorPair (budget : B*C ∣ N) (hit : Ratio (B*C) (-1 : (ZMod s)ˣ)) :
    ∃ a b : ℕ, a ∣ N ∧ b ∣ N ∧ s ∣ a+b := by
  obtain ⟨u,v,⟨a,da,ha⟩,⟨b,db,hb⟩,rel⟩ := hit
  refine ⟨a,b,da.trans budget,db.trans budget,?_⟩
  have neg : u = -v := by simpa using (div_eq_iff_eq_mul.mp rel)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ha, hb, neg, Units.val_neg, neg_add_cancel]

/-- Lift a successful coset test all the way to actual divisors. -/
theorem pairOfCoset (H : Subgroup (ZMod s)ˣ) (budget : B*C ∣ N)
    (cover : ∀ h ∈ H, Ratio B h) (right : Ratio C z)
    (hit : (-1 : (ZMod s)ˣ)/z ∈ H) :
    ∃ a b : ℕ, a ∣ N ∧ b ∣ N ∧ s ∣ a+b :=
  divisorPair budget (ratioOfCoset H cover right hit)

/-- In the second row the first denominator is pw. Multiplying the
shift and both divisors by p² reduces it to the first row. -/
theorem orderedOfPair (hp : p.Prime) (r : p % 4 = 1) (row : Row p s w N)
    (hit : ∃ a b : ℕ, a ∣ N ∧ b ∣ N ∧ s ∣ a+b) : OrderedTarget p := by
  obtain ⟨a,b,da,db,sum⟩ := hit
  rcases row with ⟨step,eq⟩ | ⟨step,eq⟩
  · subst N
    exact ErdosStraus.DivisorGrowth.orderedOfPair hp r step da db sum
  subst N
  have scaled : 4*(p*w) = p+p^2*s := by
    rw [show 4*(p*w) = p*(4*w) by ring,step]
    ring
  apply ErdosStraus.DivisorGrowth.orderedOfPair (a := p^2*a) (b := p^2*b) hp r scaled
  · rw [← mul_assoc,← pow_two]
    exact Nat.mul_dvd_mul_left _ da
  · rw [← mul_assoc,← pow_two]
    exact Nat.mul_dvd_mul_left _ db
  · rw [← Nat.mul_add]
    exact Nat.mul_dvd_mul_left _ sum

theorem orderedOfCoset (hp : p.Prime) (r : p % 4 = 1) (row : Row p s w N)
    (H : Subgroup (ZMod s)ˣ) (budget : B*C ∣ N)
    (cover : ∀ h ∈ H, Ratio B h) (right : Ratio C z)
    (hit : (-1 : (ZMod s)ˣ)/z ∈ H) : OrderedTarget p :=
  orderedOfPair hp r row (pairOfCoset H budget cover right hit)

section Projection

variable {G : Type*} [Group G] (π : (ZMod s)ˣ →* G)

/-- A quotient match suffices if the kernel consists of actual ratios. -/
theorem ratioOfProjection (cover : ∀ h ∈ π.ker, Ratio B h)
    (right : Ratio C z) (hit : π z = π t) : Ratio (B*C) t := by
  apply ratioOfCoset π.ker cover right
  change π (t/z) = 1
  rw [map_div,hit,div_eq_mul_inv,mul_inv_cancel]

/-- More than half of one fiber, counted as distinct residues of
divisors, supplies every element of the kernel as a ratio. -/
theorem coverOfHalf [NeZero s] (anchor : (ZMod s)ˣ) (V : Finset (ZMod s)ˣ)
    (supply : ∀ x ∈ V, Represented B x) (fiber : ∀ x ∈ V, π x = π anchor)
    (large : Nat.card π.ker < 2*V.card) : ∀ h ∈ π.ker, Ratio B h := by
  intro h hh
  change π h = 1 at hh
  let W := V.image (fun x => x⁻¹)
  have size : W.card = V.card :=
    Finset.card_image_of_injective V (fun _ _ eq => inv_injective eq)
  have right : ∀ y ∈ W, π anchor * π y = π h := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [map_inv,fiber _ hx,mul_inv_cancel,hh]
  obtain ⟨u,hu,v,hv,prod⟩ := ErdosStraus.RatioGluing.productOfFiberCounts
    π anchor h V W fiber right (by omega)
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨u,y,supply _ hu,supply _ hy,by rw [div_eq_mul_inv]; exact prod⟩

variable [DecidableEq G] {S U : Finset G} {g : G} {d : ℕ}

/-- The growth test operates in the quotient. Every element of U
must lift to a divisor of C. The power g^d need not itself lift to
a divisor as the overlap supplies its ratio. -/
theorem ratioOfGrowth (cover : ∀ h ∈ π.ker, Ratio B h)
    (power : g^d = π t) (union : U = S ∪ S.image (fun x => g*x))
    (small : d*(U.card-S.card) < U.card)
    (supply : ∀ u ∈ U, ∃ x, Represented C x ∧ π x = u) :
    Ratio (B*C) t := by
  obtain ⟨u,hu,hg⟩ := ErdosStraus.DivisorGrowth.overlap union small
  obtain ⟨x,hx,px⟩ := supply _ hu
  obtain ⟨y,hy,py⟩ := supply _ hg
  apply ratioOfProjection π cover (z := y/x) ⟨y,x,hy,hx,rfl⟩
  rw [map_div,px,py,mul_div_cancel_right,power]

/-- Two finite cardinality tests suffice for either row. The tests
may use blocks sharing primes provided B*C divides the available N. -/
theorem orderedOfHalfAndGrowth [NeZero s] (hp : p.Prime) (r : p % 4 = 1)
    (row : Row p s w N) (budget : B*C ∣ N)
    (anchor : (ZMod s)ˣ) (V : Finset (ZMod s)ˣ)
    (left : ∀ x ∈ V, Represented B x) (fiber : ∀ x ∈ V, π x = π anchor)
    (large : Nat.card π.ker < 2*V.card)
    (power : g^d = π (-1)) (union : U = S ∪ S.image (fun x => g*x))
    (small : d*(U.card-S.card) < U.card)
    (right : ∀ u ∈ U, ∃ x, Represented C x ∧ π x = u) : OrderedTarget p :=
  orderedOfPair hp r row (divisorPair budget
    (ratioOfGrowth π (coverOfHalf π anchor V left fiber large) power union small right))

end Projection
end ErdosStraus.QuotientHit
