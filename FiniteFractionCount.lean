import RelativeGCD
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.GCongr

/-!
# Finite counting of three-term representations

A uniform divisor maximum pays for both the multiplicative regions
and the number of dyadic intervals. No asymptotic estimates are
required in the finite argument.
-/

namespace ErdosStraus.FiniteFractionCount

open Finset ErdosStraus.GeneralAnchor

variable {n m Y U D L B : ℕ} {R : Data}

/-- The uniform divisor bound only involves numbers of polynomial size. -/
def scale (n : ℕ) := 32*(n+1)^2
def limit (n : ℕ) := 4*(scale n)^6
def tau (n : ℕ) := (range (limit n+1)).sup fun k => k.divisors.card

private theorem scaleFacts (n : ℕ) :
    1 ≤ scale n ∧ 8*(n+1) ≤ scale n ∧ 6*n^2 ≤ scale n := by
  unfold scale
  constructor
  · linarith only [Nat.zero_le n,Nat.zero_le (n^2)]
  constructor <;> linarith only [Nat.zero_le n,Nat.zero_le (n^2)]

private theorem powerBound {k : ℕ} (h : k ≤ 6) :
    scale n ^ k ≤ scale n ^ 6 :=
  Nat.pow_le_pow_right (scaleFacts n).1 h

private theorem belowLimit : scale n ≤ limit n := by
  have hi : scale n ≤ scale n ^ 6 := by simpa using (powerBound (n := n) (k := 1) (by decide))
  unfold limit
  omega

theorem tauBound {t : ℕ} (h : t ≤ limit n) : t.divisors.card ≤ tau n := by
  exact le_sup (f := fun k : ℕ => k.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem tauPos (n : ℕ) : 1 ≤ tau n := by
  simpa using tauBound ((scaleFacts n).1.trans belowLimit)

/-- Count a finite set by any covering collection of fibers. -/
private theorem fibers {α β : Type*} (S : Finset α) (f : α → β) (T : Finset β)
    (inside : ∀ x ∈ S, f x ∈ T)
    (cap : ∀ b ∈ T, ∀ s : Finset α, s ⊆ S → (∀ x ∈ s, f x = b) → s.card ≤ B) :
    S.card ≤ T.card*B := by
  classical
  have maps : (S : Set α).MapsTo f T := fun _ hx => inside _ hx
  rw [Finset.card_eq_sum_card_fiberwise maps,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b hb
  exact cap b hb _ (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)

private theorem splitBound {α : Type*} (S : Finset α) (P : α → Prop)
    (yes : ∀ s : Finset α, s ⊆ S → (∀ x ∈ s, P x) → s.card ≤ L)
    (no : ∀ s : Finset α, s ⊆ S → (∀ x ∈ s, ¬P x) → s.card ≤ B) :
    S.card ≤ L+B := by
  classical
  rw [← card_filter_add_card_filter_not (s := S) P]
  exact Nat.add_le_add (yes _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))
    (no _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

/-- Count positive pairs by their product and the first factor. -/
private theorem products {α : Type*} (S : Finset α) (f g : α → ℕ) (small : L ≤ limit n)
    (inside : ∀ x ∈ S, 0 < f x ∧ 0 < g x ∧ f x*g x ≤ L)
    (cap : ∀ s : Finset α, s ⊆ S →
      (∀ x ∈ s, ∀ y ∈ s, f x = f y ∧ g x = g y) → s.card ≤ B) :
    S.card ≤ L*(tau n*B) := by
  have cover : ∀ x ∈ S, f x*g x ∈ Icc 1 L := by
    intro x hx
    obtain ⟨hf,hg,lo⟩ := inside x hx
    exact mem_Icc.mpr ⟨Nat.mul_pos hf hg,lo⟩
  have hc : (Icc 1 L).card = L := by simp
  refine (fibers S (fun x => f x*g x) (Icc 1 L) cover (B := tau n*B) ?_).trans_eq
    (by rw [hc])
  intro t ht s sub eq
  obtain ⟨pos,lt⟩ := mem_Icc.mp ht
  have cover' : ∀ x ∈ s, f x ∈ t.divisors :=
    fun x hx => Nat.mem_divisors.mpr ⟨⟨g x,(eq x hx).symm⟩,by omega⟩
  refine (fibers s f t.divisors cover' (B := B) ?_).trans
    (Nat.mul_le_mul_right _ (tauBound (lt.trans small)))
  intro i _ u sub' fixed
  apply cap u (sub'.trans sub)
  intro x hx y hy
  have same := (fixed x hx).trans (fixed y hy).symm
  refine ⟨same,Nat.eq_of_mul_eq_mul_left (inside x (sub (sub' hx))).1 ?_⟩
  exact (eq x (sub' hx)).trans (by rw [same]; exact (eq y (sub' hy)).symm)

/-- There are at most four sign choices at fixed absolute values. -/
private theorem signedPairs (S : Finset (ℤ × ℤ)) (small : L ≤ limit n)
    (inside : ∀ w ∈ S, (w.2.natAbs+1)*(w.1.natAbs+1) ≤ L) :
    S.card ≤ L*(tau n*4) := by
  apply products S (fun w => w.2.natAbs+1) (fun w => w.1.natAbs+1) small
    (fun w hw => ⟨by omega,by omega,inside w hw⟩)
  intro s _ fixed
  have ht : s.card ≤ (univ : Finset (Bool × Bool)).card := by
    apply card_le_card_of_injOn (fun w : ℤ × ℤ => (decide (0 ≤ w.1),decide (0 ≤ w.2)))
    · exact fun _ _ => mem_univ _
    · intro x hx y hy e
      obtain ⟨h₁,h₂⟩ := fixed x hx y hy
      simp only [Prod.mk.injEq,decide_eq_decide] at e
      exact Prod.ext (by omega) (by omega)
  simpa using ht


private theorem logBound (hn : 0 < n) : Nat.log 2 (2*n)+1 ≤ tau n := by
  have ht : 2*n ≤ scale n := by have := scaleFacts n; omega
  have dv := tauBound ((Nat.pow_log_le_self 2
    (show 2*n ≠ 0 by omega)).trans (ht.trans belowLimit))
  simpa [Nat.divisors_prime_pow Nat.prime_two] using dv

/-- A pattern is common to the family of points under consideration. -/
structure Budget (R : Data) (n Y : ℕ) : Prop where
  hn : 0 < n
  hm : R.m ≤ 3*n
  da : R.A ∣ n
  db : R.B ∣ n
  dd : R.D ∣ n
  hy : 0 < Y
  yl : n ≤ R.m*Y^2
  yu : Y ≤ n+1

def Good (w : Sample R) : Prop :=
  ∃ r s t : ℕ, ErdosStraus.RelativeGCD.Certificate R r s t w.1 w.2

namespace Budget

variable (h : Budget R n Y)
include h

theorem smallA : R.A ≤ scale n := by
  have := Nat.le_of_dvd h.hn h.da
  have := scaleFacts n
  omega

theorem smallB : R.B ≤ scale n := by
  have := Nat.le_of_dvd h.hn h.db
  have := scaleFacts n
  omega

theorem smallD : R.D ≤ scale n := by
  have := Nat.le_of_dvd h.hn h.dd
  have := scaleFacts n
  omega

theorem smallM : R.m ≤ scale n := by have := h.hm; have := scaleFacts n; omega
theorem smallY : 8*Y ≤ scale n := by have := h.yu; have := scaleFacts n; omega

theorem sizes {w : Sample R} (hv : Good w) :
    w.1 ≤ scale n ∧ w.2.c ≤ scale n ∧ w.2.f ≤ scale n ∧ w.2.b ≤ scale n ∧
      w.2.Q ≤ scale n ∧ w.2.T ≤ scale n^4 := by
  obtain ⟨_,_,_,v⟩ := hv
  obtain ⟨a,c,f,b⟩ := v.parameterBounds h.hn h.da h.db
  have q := v.firstBounds.2.2.1
  have := Nat.le_of_dvd h.hn h.da
  have := scaleFacts n
  have a' : w.1 ≤ scale n := by omega
  have c' : w.2.c ≤ scale n := by omega
  have b' : w.2.b ≤ scale n := by omega
  refine ⟨a',c',by omega,b',by omega,?_⟩
  calc
    _ ≤ w.2.T+R.D := by omega
    _ = R.m*w.1*w.2.b*w.2.c := w.2.rowT
    _ ≤ scale n*scale n*scale n*scale n := by have := h.smallM; gcongr
    _ = _ := by ring

theorem largeCofactor {w : Sample R} (hv : Good w) (big : 3*Y < w.2.c*w.2.f) :
    w.1 ≤ Y := by
  obtain ⟨_,_,_,v⟩ := hv
  have sml := v.firstBounds.2.1
  have hA := Nat.le_of_dvd h.hn h.da
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R.m*(3*Y) by have := R.posM; have := h.hy; positivity)
  calc
    _ ≤ R.m*(w.2.c*w.2.f)*w.1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big.le)
    _ = R.m*w.1*w.2.c*w.2.f := by ring
    _ ≤ 3*R.A := sml
    _ ≤ 3*n := Nat.mul_le_mul_left _ hA
    _ ≤ 3*(R.m*Y^2) := Nat.mul_le_mul_left _ h.yl
    _ = _ := by ring

theorem largeSecond {w : Sample R} (hv : Good w) (big : 3*Y < w.1*w.2.f) :
    R.B*w.2.c ≤ R.m*R.d*R.e*Y := by
  obtain ⟨_,_,_,v⟩ := hv
  have hl : R.A*R.B ≤ R.d*n := by
    have le := Nat.le_of_dvd h.hn (Nat.lcm_dvd h.da h.db)
    rw [← Nat.gcd_mul_lcm R.A R.B]
    exact Nat.mul_le_mul_left _ le
  have he : 1 ≤ R.e := Nat.pos_of_dvd_of_pos w.2.dividesQ w.2.posQ
  have hm := R.posM
  have hy := h.hy
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R.m*(3*Y) by positivity)
  calc
    _ ≤ R.m*(w.1*w.2.f)*(R.B*w.2.c) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big.le)
    _ = R.m*w.1*w.2.c*w.2.f*R.B := by ring
    _ ≤ 3*R.A*R.B := Nat.mul_le_mul_right _ v.firstBounds.2.1
    _ = 3*(R.A*R.B) := by ring
    _ ≤ 3*(R.d*(R.m*Y^2)) := Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_left _ h.yl))
    _ ≤ 3*(R.d*(R.m*Y^2))*(R.m*R.e) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm he)
    _ = _ := by ring

theorem stripHeight {w : Sample R} (hv : Good w) (big : 3*Y < w.1*w.2.f)
    (hu : 0 < U) (lo : U ≤ w.2.Q) : w.2.T ≤ height R w.1 U Y := by
  have bc := h.largeSecond hv big
  obtain ⟨_,_,_,v⟩ := hv
  apply (Nat.le_div_iff_mul_le hu).mpr
  calc
    _ ≤ w.2.T*w.2.Q := Nat.mul_le_mul_left _ lo
    _ = w.2.Q*w.2.T := by ring
    _ ≤ 2*R.m*R.B*w.2.c*w.1^2 := v.productBound.2.le
    _ = 2*R.m*(R.B*w.2.c)*w.1^2 := by ring
    _ ≤ 2*R.m*(R.m*R.d*R.e*Y)*w.1^2 := by gcongr
    _ = _ := by ring

end Budget


private theorem sameQC {w z : Sample R} (ha : w.1 = z.1) (hq : w.2.Q = z.2.Q)
    (hc : w.2.c = z.2.c) : w = z := by
  obtain ⟨a,w⟩ := w
  obtain ⟨b,z⟩ := z
  change a = b at ha
  subst b
  change w.Q = z.Q at hq
  change w.c = z.c at hc
  have ht : w.T = z.T := by
    apply Nat.eq_of_mul_eq_mul_left w.posQ
    rw [w.prod,hc,hq,← z.prod]
  exact congrArg (Sigma.mk a) (w.extQT z hq ht)

private theorem sameCF {w z : Sample R} (hc : w.2.c = z.2.c) (hf : w.2.f = z.2.f)
    (hq : w.2.Q = z.2.Q) : w = z := by
  refine sameQC ?_ hq hc
  have hp := R.posM
  have hpos := w.2.posQ
  have hf' := Nat.pos_of_mul_pos_left (show 0 < R.m*w.1*w.2.c*w.2.f by rw [← w.2.rowQ]; omega)
  have hc' := w.2.posC
  apply Nat.eq_of_mul_eq_mul_left (show 0 < R.m*w.2.c*w.2.f by positivity)
  calc
    _ = R.m*w.1*w.2.c*w.2.f := by ring
    _ = R.m*z.1*z.2.c*z.2.f := by rw [← w.2.rowQ,hq,z.2.rowQ]
    _ = _ := by rw [hc,hf]; ring

private theorem sameAF {w z : Sample R} (ha : w.1 = z.1) (hf : w.2.f = z.2.f)
    (hb : w.2.b = z.2.b) : w = z := by
  have hp := w.2.posT
  have pos := Nat.pos_of_mul_pos_right
    (show 0 < R.m*w.1*w.2.b*w.2.c by rw [← w.2.rowT]; omega)
  have hq : w.2.Q = z.2.Q := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left pos)
    rw [w.2.equationQ,hf,hb,ha,z.2.equationQ]
  refine sameQC ha hq ?_
  have hpos := w.2.posQ
  have hf' := Nat.pos_of_mul_pos_left (show 0 < R.m*w.1*w.2.c*w.2.f by rw [← w.2.rowQ]; omega)
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos w.2.posScale hf')
  calc
    _ = R.m*w.1*w.2.c*w.2.f := by ring
    _ = R.m*z.1*z.2.c*z.2.f := by rw [← w.2.rowQ,hq,z.2.rowQ]
    _ = _ := by rw [hf,ha]; ring

/-- The factor tested in the large-a branch. -/
theorem firstDivisor (w : Sample R) :
    w.2.Q ∣ R.A*R.B+R.m*R.D*w.2.c*w.2.f^2 := by
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right w.2.Q R.B)).mpr
  refine ⟨R.m*w.2.c*w.2.f*w.2.b,?_⟩
  have e₁ := congrArg (R.m*w.2.c*w.2.f * ·) w.2.equationQ
  have e₂ := congrArg (R.B * ·) w.2.rowQ
  linarith only [e₁,e₂]

namespace Budget

variable (h : Budget R n Y)
include h

theorem cfBound (S : Finset (Sample R)) (good : ∀ w ∈ S, Good w)
    (inside : ∀ w ∈ S, w.2.c*w.2.f ≤ 3*Y) :
    S.card ≤ 3*Y*(tau n*tau n) := by
  have small : 3*Y ≤ limit n := (show 3*Y ≤ scale n by have := h.smallY; omega).trans belowLimit
  refine products S (fun w => w.2.c) (fun w => w.2.f) small ?_ ?_
  · intro w hw
    obtain ⟨_,_,_,v⟩ := good w hw
    exact ⟨w.2.posC,v.relative.pf,inside w hw⟩
  intro s sub fixed
  by_cases non : s.Nonempty
  · obtain ⟨z,hz⟩ := non
    let N := R.A*R.B+R.m*R.D*z.2.c*z.2.f^2
    have size : N ≤ limit n := by
      obtain ⟨_,hc,hf,_⟩ := h.sizes (good _ (sub hz))
      have := h.smallA
      have := h.smallB
      have := h.smallD
      have := h.smallM
      calc
        N ≤ scale n*scale n+scale n*scale n*scale n*scale n^2 := by unfold N; gcongr
        _ = scale n^2+scale n^5 := by ring
        _ ≤ limit n := by
          unfold limit
          have := powerBound (n := n) (k := 2) (by decide)
          have := powerBound (n := n) (k := 5) (by decide)
          omega
    refine le_trans (b := N.divisors.card) ?_ (tauBound size)
    apply card_le_card_of_injOn (fun w : Sample R => w.2.Q)
    · intro w hw
      have pos : 0 < N := by unfold N; have := R.posA; have := R.posB; positivity
      have dv := firstDivisor w
      rw [(fixed w hw z hz).1,(fixed w hw z hz).2] at dv
      exact Nat.mem_divisors.mpr ⟨dv,pos.ne'⟩
    · intro x hx y hy eq
      exact sameCF (fixed x hx y hy).1 (fixed x hx y hy).2 eq
  · simp [not_nonempty_iff_eq_empty.mp non]

theorem afBound (S : Finset (Sample R)) (good : ∀ w ∈ S, Good w)
    (inside : ∀ w ∈ S, w.1*w.2.f ≤ 3*Y) :
    S.card ≤ 3*Y*(tau n*tau n) := by
  have small : 3*Y ≤ limit n := (show 3*Y ≤ scale n by have := h.smallY; omega).trans belowLimit
  refine products S (fun w => w.1) (fun w => w.2.f) small ?_ ?_
  · intro w hw
    obtain ⟨_,_,_,v⟩ := good w hw
    exact ⟨w.2.posA,v.relative.pf,inside w hw⟩
  intro s sub fixed
  by_cases non : s.Nonempty
  · obtain ⟨z,hz⟩ := non
    let N := R.B*z.1+R.D*z.2.f
    have size : N ≤ limit n := by
      obtain ⟨ha,_,hf,_⟩ := h.sizes (good _ (sub hz))
      have := h.smallB
      have := h.smallD
      calc
        N ≤ scale n*scale n+scale n*scale n := by unfold N; gcongr
        _ = 2*scale n^2 := by ring
        _ ≤ limit n := by
          unfold limit
          have := powerBound (n := n) (k := 2) (by decide)
          omega
    refine le_trans (b := N.divisors.card) ?_ (tauBound size)
    apply card_le_card_of_injOn (fun w : Sample R => w.2.b)
    · intro w hw
      have pos : 0 < N := by unfold N; have := R.posB; have := z.2.posA; positivity
      have dv : w.2.b ∣ R.B*w.1+R.D*w.2.f := ⟨_,w.2.equationQ.symm.trans (mul_comm _ _)⟩
      rw [congrArg (R.B * ·) (fixed w hw z hz).1,(fixed w hw z hz).2] at dv
      exact Nat.mem_divisors.mpr ⟨dv,pos.ne'⟩
    · intro x hx y hy eq
      exact sameAF (fixed x hx y hy).1 (fixed x hx y hy).2 eq
  · simp [not_nonempty_iff_eq_empty.mp non]

end Budget


private theorem freeze (S : Finset (Sample R)) (a : ℕ) (fixed : ∀ w ∈ S, w.1 = a) :
    ∃ s : Finset (Point R a), s.card = S.card ∧ ∀ x ∈ s, (⟨a,x⟩ : Sample R) ∈ S := by
  classical
  let f : (↥S) → Point R a := fun w => (fixed w.1 w.2) ▸ w.1.2
  have back (w : ↥S) : (⟨a,f w⟩ : Sample R) = w.1 := by
    obtain ⟨⟨b,z⟩,hz⟩ := w
    have eq : b = a := fixed ⟨b,z⟩ hz
    subst b
    rfl
  have inj : Function.Injective f := by
    intro w z e
    apply Subtype.ext
    rw [← back w,← back z,e]
  refine ⟨S.attach.image f,by rw [card_image_of_injective _ inj,card_attach],?_⟩
  intro x hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  rw [back]
  exact w.2

def Exceptional (U Y : ℕ) (w : Sample R) : Prop :=
  U < R.m*w.1*R.e ∨ height R w.1 U Y < R.m*w.1*R.d ∨
  line w.2 = (Sample.base (stripFamily R U Y) w).value

namespace Budget

variable (h : Budget R n Y)
include h

private theorem localLimits {a : ℕ} {x : Point R a} (hx : Good (⟨a,x⟩ : Sample R)) :
    x.Q+R.A ≤ limit n ∧ x.T+R.D ≤ limit n ∧ line x+2*R.A*R.D ≤ limit n := by
  have ss := h.sizes hx
  have hq : x.Q ≤ scale n := ss.2.2.2.2.1
  have ht : x.T ≤ scale n^4 := ss.2.2.2.2.2
  have ha := h.smallA
  have hd := h.smallD
  have p₁ : scale n ≤ scale n^6 := by simpa using (powerBound (n := n) (k := 1) (by decide))
  have p₂ := powerBound (n := n) (k := 2) (by decide)
  have p₄ := powerBound (n := n) (k := 4) (by decide)
  have p₅ := powerBound (n := n) (k := 5) (by decide)
  unfold limit
  refine ⟨by omega,by omega,?_⟩
  calc
    _ ≤ scale n*scale n^4+scale n*scale n+2*scale n*scale n := by unfold line; gcongr
    _ = scale n^5+3*scale n^2 := by ring
    _ ≤ _ := by omega

private theorem localExceptional (a : ℕ) (s : Finset (Point R a))
    (good : ∀ x ∈ s, Good (⟨a,x⟩ : Sample R))
    (qbox : ∀ x ∈ s, U ≤ x.Q ∧ x.Q < 2*U)
    (tbox : ∀ x ∈ s, x.T ≤ height R a U Y)
    (exc : ∀ x ∈ s, Exceptional U Y (⟨a,x⟩ : Sample R)) :
    s.card ≤ 2*tau n := by
  by_cases non : s.Nonempty
  · obtain ⟨x,hx⟩ := non
    obtain ⟨sq,st,sl⟩ := h.localLimits (good x hx)
    let z := stripFamily R U Y a ⟨x.reference⟩
    by_cases narrowQ : U < R.m*a*R.e
    · have eq (w : Point R a) (hw : w ∈ s) : w.Q = z.Q :=
        (stripShort w (qbox w hw) (tbox w hw)).1 narrowQ
      have cnt := fixedQCount s x.Q (fun w hw => (eq w hw).trans (eq x hx).symm)
      have upper := tauBound ((Nat.div_le_self (x.Q+R.A) (R.m*a)).trans sq)
      omega
    by_cases narrowT : height R a U Y < R.m*a*R.d
    · have eq (w : Point R a) (hw : w ∈ s) : w.T = z.T :=
        (stripShort w (qbox w hw) (tbox w hw)).2 narrowT
      have cnt := fixedTCount s x.T (fun w hw => (eq w hw).trans (eq x hx).symm)
      have upper := tauBound ((Nat.div_le_self (x.T+R.D) (R.m*a)).trans st)
      omega
    have eq (w : Point R a) (hw : w ∈ s) : line w = z.value :=
      ((exc w hw).resolve_left narrowQ).resolve_left narrowT
    have cnt := lineCount s (line x) (fun w hw => (eq w hw).trans (eq x hx).symm)
    have upper := tauBound ((Nat.div_le_self (line x+2*R.A*R.D) (R.m*a^2)).trans sl)
    omega
  · simp [not_nonempty_iff_eq_empty.mp non]

theorem exceptional (S : Finset (Sample R)) (good : ∀ w ∈ S, Good w)
    (small : ∀ w ∈ S, w.1 ≤ Y)
    (qbox : ∀ w ∈ S, U ≤ w.2.Q ∧ w.2.Q < 2*U)
    (tbox : ∀ w ∈ S, w.2.T ≤ height R w.1 U Y)
    (exc : ∀ w ∈ S, Exceptional U Y w) :
    S.card ≤ Y*(2*tau n) := by
  have cover : ∀ w ∈ S, w.1 ∈ Icc 1 Y :=
    fun w hw => mem_Icc.mpr ⟨w.2.posA,small _ hw⟩
  refine (fibers S Sigma.fst _ cover (B := 2*tau n) ?_).trans_eq (by simp)
  intro a _ s sub fixed
  obtain ⟨t,eq,inside⟩ := freeze s a fixed
  rw [← eq]
  exact h.localExceptional a t (U := U)
    (fun w hw => good _ (sub (inside w hw))) (fun w hw => qbox _ (sub (inside w hw)))
    (fun w hw => tbox _ (sub (inside w hw))) (fun w hw => exc _ (sub (inside w hw)))

end Budget


namespace Budget

variable (h : Budget R n Y)
include h

private theorem codeLimit {j i : ℤ}
    (small : (i.natAbs+1)*(j.natAbs+1) ≤ 8*Y) :
    (K R j i).natAbs ≤ limit n := by
  have hd := (Nat.le_of_dvd R.posA (Nat.gcd_dvd_left R.A R.B)).trans h.smallA
  have he := (Nat.le_of_dvd R.posD (Nat.gcd_dvd_right R.B R.D)).trans h.smallD
  change R.d ≤ scale n at hd
  change R.e ≤ scale n at he
  have p := small.trans h.smallY
  rw [add_mul,mul_add] at p
  have hi : i.natAbs ≤ scale n := by omega
  have hj : j.natAbs ≤ scale n := by omega
  have := h.smallA
  have := h.smallD
  unfold K
  apply le_trans (Int.natAbs_add_le _ _)
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  calc
    _ ≤ scale n*scale n*scale n+scale n*scale n*scale n := by gcongr
    _ = 2*scale n^3 := by ring
    _ ≤ limit n := by
      have := powerBound (n := n) (k := 3) (by decide)
      unfold limit
      omega

theorem regular (S : Finset (Sample R))
    (qbox : ∀ w ∈ S, U ≤ w.2.Q ∧ w.2.Q < 2*U)
    (tbox : ∀ w ∈ S, w.2.T ≤ height R w.1 U Y)
    (off : ∀ w ∈ S, ¬ Exceptional U Y w) :
    S.card ≤ 8*Y*(tau n*4)*tau n := by
  let ref := stripFamily R U Y
  let f := fun w : Sample R => (Sample.j ref w,Sample.i ref w)
  let pairs := S.image f
  have small : ∀ t ∈ pairs, (t.2.natAbs+1)*(t.1.natAbs+1) ≤ 8*Y := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    have cond := off w hw
    unfold Exceptional at cond
    push Not at cond
    exact stripProduct w.2 (qbox w hw) (tbox w hw) cond.1 cond.2.1
  have cnt := signedPairs pairs (h.smallY.trans belowLimit) small
  have avoid : ∀ w ∈ S, line w.2 ≠ (Sample.base ref w).value :=
    fun w hw eq => off w hw (Or.inr (Or.inr eq))
  calc
    _ ≤ ∑ t ∈ pairs, (K R t.1 t.2).natAbs.divisors.card :=
      Sample.sumBound ref S pairs avoid (fun w hw => mem_image_of_mem f hw)
    _ ≤ ∑ _t ∈ pairs, tau n :=
      sum_le_sum fun t ht => tauBound (h.codeLimit (small t ht))
    _ = pairs.card*tau n := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ cnt

theorem strip (S : Finset (Sample R)) (good : ∀ w ∈ S, Good w)
    (big₁ : ∀ w ∈ S, 3*Y < w.2.c*w.2.f)
    (big₂ : ∀ w ∈ S, 3*Y < w.1*w.2.f) (hu : 0 < U)
    (qbox : ∀ w ∈ S, U ≤ w.2.Q ∧ w.2.Q < 2*U) :
    S.card ≤ 34*Y*tau n^2 := by
  have hb : ∀ w ∈ S, w.2.T ≤ height R w.1 U Y :=
    fun w hw => h.stripHeight (good w hw) (big₂ w hw) hu (qbox w hw).1
  have sz : ∀ w ∈ S, w.1 ≤ Y :=
    fun w hw => h.largeCofactor (good w hw) (big₁ w hw)
  refine (splitBound S (Exceptional U Y)
    (L := Y*(2*tau n)) (B := 8*Y*(tau n*4)*tau n) ?_ ?_).trans ?_
  · intro s sub exc
    exact h.exceptional s (fun w hw => good w (sub hw)) (fun w hw => sz w (sub hw))
      (fun w hw => qbox w (sub hw)) (fun w hw => hb w (sub hw)) exc
  · intro s sub off
    exact h.regular s (fun w hw => qbox w (sub hw)) (fun w hw => hb w (sub hw)) off
  · have aux := Nat.mul_le_mul_left (Y*tau n) (tauPos n)
    linarith only [aux]

theorem dyadic (S : Finset (Sample R)) (good : ∀ w ∈ S, Good w)
    (big₁ : ∀ w ∈ S, 3*Y < w.2.c*w.2.f)
    (big₂ : ∀ w ∈ S, 3*Y < w.1*w.2.f) :
    S.card ≤ 34*Y*tau n^3 := by
  let idx := fun w : Sample R => Nat.log 2 w.2.Q
  have cover : ∀ w ∈ S, idx w ∈ range (Nat.log 2 (2*n)+1) := by
    intro w hw
    obtain ⟨_,_,_,v⟩ := good w hw
    have hq := v.firstBounds.2.2.1.trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd h.hn h.da))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hq))
  refine (fibers S idx _ cover (B := 34*Y*tau n^2) ?_).trans ?_
  · intro i _ s sub fixed
    apply h.strip s (fun w hw => good w (sub hw)) (fun w hw => big₁ w (sub hw))
      (fun w hw => big₂ w (sub hw)) (by positivity : 0 < 2^i)
    intro w hw
    have e : Nat.log 2 w.2.Q = i := fixed w hw
    rw [← e]
    refine ⟨Nat.pow_log_le_self _ w.2.posQ.ne',?_⟩
    simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) w.2.Q
  · rw [card_range]
    exact (Nat.mul_le_mul_right _ (logBound h.hn)).trans_eq (by ring)

/-- A complete bound for a single pattern, including all ranges. -/
theorem pattern (S : Finset (Sample R)) (good : ∀ w ∈ S, Good w) :
    S.card ≤ 40*Y*tau n^3 := by
  let M := 3*Y*(tau n*tau n)
  refine (splitBound S (fun w => w.2.c*w.2.f ≤ 3*Y)
    (L := M) (B := M+34*Y*tau n^3) ?_ ?_).trans ?_
  · intro s sub yes
    exact h.cfBound s (fun w hw => good w (sub hw)) yes
  · intro s sub no
    apply splitBound s (fun w => w.1*w.2.f ≤ 3*Y)
    · intro t sb yes
      exact h.afBound t (fun w hw => good w (sub (sb hw))) yes
    · intro t sb no'
      exact h.dyadic t (fun w hw => good w (sub (sb hw)))
        (fun w hw => lt_of_not_ge (no w (sb hw))) (fun w hw => lt_of_not_ge (no' w hw))
  · have aux := Nat.mul_le_mul_left (Y*tau n^2) (tauPos n)
    unfold M
    linarith only [aux]

end Budget


open ErdosStraus.RelativeGCD

abbrev Denoms := ℕ × ℕ × ℕ

def Represents (m n : ℕ) (x : Denoms) : Prop :=
  Triple m n x.1 x.2.1 x.2.2

def key (n : ℕ) (x : Denoms) : Denoms :=
  (numerator x.1 n,numerator x.2.1 n,numerator x.2.2 n)

def unpack (n : ℕ) (w : Sample R) : Denoms :=
  (n/R.A*(w.1*w.2.c*w.2.f),n/R.B*(w.2.b*w.2.c*w.2.f),n/R.D*(w.1*w.2.b*w.2.c))

private theorem dataEq {R V : Data} (em : R.m = V.m)
    (eq : (R.A,R.B,R.D) = (V.A,V.B,V.D)) : R = V := by
  cases R
  cases V
  simp_all only [Prod.mk.injEq]

private theorem liftOne {x : Denoms} (h : Represents m n x) (cop : m.Coprime n)
    (em : R.m = m) (eq : key n x = (R.A,R.B,R.D)) :
    ∃ w : Sample R, Good w ∧ unpack n w = x := by
  obtain ⟨x,y,z⟩ := x
  change Triple m n x y z at h
  obtain ⟨V,a,w,vm,va,vb,vd,_,_,_,cert⟩ := h.toPoint cop
  have same : V = R := dataEq (vm.trans em.symm) (by rw [va,vb,vd]; exact eq)
  subst V
  refine ⟨⟨a,w⟩,⟨_,_,_,cert⟩,?_⟩
  have hy := h.px.trans_le h.xy
  have hz := hy.trans_le h.yz
  simp only [unpack,va,vb,vd,← cert.relative.er,← cert.relative.es,← cert.relative.et,
    ← reconstruct h.px h.pn,← reconstruct hy h.pn,← reconstruct hz h.pn]

/-- One coding choice per triple suffices since unpacking recovers
the original triple. -/
private theorem oneKey (S : Finset Denoms) (good : ∀ x ∈ S, Represents m n x)
    (cop : m.Coprime n) (yl : n ≤ m*Y^2) (yu : Y ≤ n+1) (hy : 0 < Y)
    (fixed : ∀ x ∈ S, ∀ y ∈ S, key n x = key n y) :
    S.card ≤ 40*Y*tau n^3 := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have h : Triple m n x.1 x.2.1 x.2.2 := good x hx
    obtain ⟨R,_,_,em,ea,eb,ed,da,db,dd,_⟩ := h.toPoint cop
    have budget : Budget R n Y :=
      ⟨h.pn,em.symm ▸ h.smallNumerator,da,db,dd,hy,by rw [em]; exact yl,yu⟩
    have maps : ∀ z : ↥S, ∃ w : Sample R, Good w ∧ unpack n w = z.1 := by
      intro z
      apply liftOne (good _ z.2) cop em
      rw [ea,eb,ed]
      exact fixed _ z.2 x hx
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice maps
    have inj : Function.Injective f := by
      intro w z eq
      apply Subtype.ext
      rw [← (hf w).2,← (hf z).2,eq]
    have v := budget.pattern (S.attach.image f) (by
      intro w hw
      obtain ⟨z,_,rfl⟩ := mem_image.mp hw
      exact (hf z).1)
    rwa [card_image_of_injective _ inj,card_attach] at v
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem reducedCount (S : Finset Denoms) (good : ∀ x ∈ S, Represents m n x)
    (cop : m.Coprime n) (yl : n ≤ m*Y^2) (yu : Y ≤ n+1) (hy : 0 < Y) :
    S.card ≤ 40*Y*tau n^6 := by
  let P := n.divisors ×ˢ (n.divisors ×ˢ n.divisors)
  have cover : ∀ x ∈ S, key n x ∈ P := by
    intro x hx
    have h : Triple m n x.1 x.2.1 x.2.2 := good x hx
    obtain ⟨R,_,_,_,ea,eb,ed,da,db,dd,_⟩ := h.toPoint cop
    unfold key P
    rw [← ea,← eb,← ed]
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨da,h.pn.ne'⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨db,h.pn.ne'⟩,Nat.mem_divisors.mpr ⟨dd,h.pn.ne'⟩⟩⟩
  refine (fibers S _ _ cover (B := 40*Y*tau n^3) ?_).trans ?_
  · intro i _ s sub fixed
    exact oneKey s (fun x hx => good _ (sub hx)) cop yl yu hy
      (fun x hx y hy => (fixed x hx).trans (fixed y hy).symm)
  · have cnt := tauBound ((show n ≤ scale n by have := scaleFacts n; omega).trans belowLimit)
    have card : P.card ≤ tau n^3 := by
      unfold P
      rw [card_product,card_product]
      exact (Nat.mul_le_mul cnt (Nat.mul_le_mul cnt cnt)).trans_eq (by ring)
    exact (Nat.mul_le_mul_right _ card).trans_eq (by ring)

theorem tauMono {k : ℕ} (h : k ≤ n) : tau k ≤ tau n := by
  apply Finset.sup_le
  intro t ht
  have le : limit k ≤ limit n := by unfold limit scale; gcongr
  exact tauBound ((Nat.le_of_lt_succ (mem_range.mp ht)).trans le)

def level (m n : ℕ) := Nat.sqrt (n/m)+1

theorem levelBounds (hm : 0 < m) :
    0 < level m n ∧ level m n ≤ n+1 ∧ n ≤ m*(level m n)^2 := by
  refine ⟨Nat.succ_pos _,Nat.succ_le_succ ((Nat.sqrt_le_self _).trans (Nat.div_le_self n m)),?_⟩
  have h : n/m < (level m n)^2 := Nat.lt_succ_sqrt' _
  have e := (Nat.div_lt_iff_lt_mul hm).mp h
  rw [mul_comm] at e
  exact e.le

/-- No reduction assumption on the numerator and denominator. -/
theorem finiteCount (S : Finset Denoms) (good : ∀ x ∈ S, Represents m n x) :
    S.card ≤ 40*level m n*tau n^6 := by
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have h : Triple m n x.1 x.2.1 x.2.2 := good x hx
    obtain ⟨red,cop,le,eq⟩ := h.reduce
    have ratio : n/m = numerator m n / reduced m n := by
      calc
        _ = (reduced m n*n)/(reduced m n*m) := (Nat.mul_div_mul_left _ _ red.pm).symm
        _ = (m*numerator m n)/(m*reduced m n) := by rw [mul_comm _ n,eq,mul_comm _ m]
        _ = _ := Nat.mul_div_mul_left _ _ h.pm
    obtain ⟨hy,yu,yl⟩ := levelBounds (n := numerator m n) red.pm
    have bound := reducedCount S (fun z hz => (Triple.reduce (good z hz)).1) cop yl yu hy
    have lv : level m n = level (reduced m n) (numerator m n) := by unfold level; rw [ratio]
    rw [lv]
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tauMono le) _))
  · simp [not_nonempty_iff_eq_empty.mp ne]

/-- The full set is finite. The next bound therefore counts all solutions. -/
theorem finiteRepresentations (m n : ℕ) : {x | Represents m n x}.Finite := by
  by_contra bad
  obtain ⟨S,sub,card⟩ := Set.Infinite.exists_subset_card_eq bad (40*level m n*tau n^6+1)
  have h := finiteCount S (m := m) (n := n) (fun _ hw => sub hw)
  omega

theorem count (m n : ℕ) :
    {x | Represents m n x}.ncard ≤ 40*level m n*tau n^6 := by
  have fin := finiteRepresentations m n
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact finiteCount _ (fun _ hw => fin.mem_toFinset.mp hw)

end ErdosStraus.FiniteFractionCount
