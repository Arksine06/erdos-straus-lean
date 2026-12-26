import UpstreamTarget
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree

namespace ErdosStraus.Oriented
open ErdosStraus.Upstream

/-- D = 4*w-1. The square divisibility is the single-modulus test. -/
def Row (p u w : ℕ) : Prop :=
  0 < u ∧ 0 < w ∧ 4*u < p ∧ u ∣ w^2 ∧ 4*w-1 ∣ p+4*u

def Solution (p x w z : ℕ) : Prop :=
  0 < x ∧ ¬ p ∣ x ∧ x < p*w ∧ p*w < p*z ∧
    (4 / p : ℚ) = 1 / x + 1 / (↑(p*w) : ℚ) + 1 / (↑(p*z) : ℚ)

theorem modulus {c i w D : ℕ} (hc : Squarefree c) (hi : 0 < i)
    (hd : D+1 = 4*w) : c*i^2 ∣ w^2 ↔ 4*c*i ∣ D+1 := by
  rw [hd, mul_assoc 4 c i, Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)]
  constructor
  · intro h
    have h1 := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      (dvd_trans (dvd_mul_left (i^2) c) h)
    obtain ⟨t,rfl⟩ := h1
    rw [mul_pow, mul_comm c, Nat.mul_dvd_mul_iff_left (Nat.pow_pos hi)] at h
    rw [mul_comm c, Nat.mul_dvd_mul_iff_left hi]
    exact (hc.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp h
  · rintro ⟨t,rfl⟩
    exact ⟨c*t^2, by ring⟩

/-- The strict cutoff detects exactly the orientation with the smaller endpoint first. -/
theorem orientation {p x w z u : ℕ} (hu : 0 < u) (hw : 0 < w)
    (h : 4*x*w = p*w+x+u) (link : x*w = u*z) : 4*u < p ↔ w < z := by
  constructor
  · intro b
    apply Nat.lt_of_mul_lt_mul_left (a := u)
    rw [← link]
    apply Nat.mul_lt_mul_of_pos_right _ hw
    apply Nat.lt_of_mul_lt_mul_left (a := 4)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right b hw) (by omega : p*w ≤ 4*x*w))
  · intro lt
    have h1 := Nat.mul_le_mul_left u (show w+1 ≤ z by omega)
    rw [← link, mul_add, mul_one] at h1
    have h2 : u < x := Nat.lt_of_mul_lt_mul_right (by omega : u*w < x*w)
    have h3 := Nat.le_mul_of_pos_right (x-u) hw
    rw [Nat.sub_mul] at h3
    suffices 4*u*w < p*w from Nat.lt_of_mul_lt_mul_right this
    rw [mul_assoc 4] at h ⊢
    omega

private theorem rat {p x w z : ℕ} (hp : 0 < p) (hx : 0 < x)
    (hw : 0 < w) (hz : 0 < z) :
    (4 / p : ℚ) = 1 / x + 1 / (↑(p*w) : ℚ) + 1 / (↑(p*z) : ℚ) ↔
    4*x*(w*z) = p*(w*z) + x*(w+z) := by
  rw [← crossMultiplyIff hp hx (Nat.mul_pos hp hw) (Nat.mul_pos hp hz)]
  have h1 : 4*x*(p*w)*(p*z) = p^2*(4*x*(w*z)) := by ring
  have h2 : p*(x*(p*w)+x*(p*z)+p*w*(p*z)) = p^2*(p*(w*z)+x*(w+z)) := by ring
  rw [h1,h2]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp),congrArg _⟩

theorem forward {p u w : ℕ} (r : Row p u w) :
    ∃ x z : ℕ, Solution p x w z ∧ x*w = u*z := by
  obtain ⟨hu, hw, b, hs, q, hq⟩ := r
  have hp : 0 < p := by omega
  have he : p + 4*u + q = 4*(q*w) := by
    calc
      _ = (4*w-1+1)*q := by rw [hq,add_mul,one_mul]
      _ = _ := by rw [show 4*w-1+1 = 4*w by omega]; ring
  have h3 := Nat.mul_le_mul_right q (show 3 ≤ 4*w-1 by omega)
  let x := q*w-u
  have hx1 : x+u = q*w := by unfold x; omega
  have hx2 : 4*x = p+q := by omega
  have hx : 0 < x := by omega
  have hxp : x < p := by omega
  have hd : u ∣ x*w := by
    apply (Nat.dvd_add_right (dvd_mul_right u w)).mp
    rw [← add_mul, add_comm u, hx1, mul_assoc, ← sq]
    exact dvd_mul_of_dvd_right hs q
  obtain ⟨z,link⟩ := hd
  have h : 4*x*w = p*w+x+u := by rw [hx2,add_mul,add_assoc,hx1]
  have hlt := (orientation hu hw h link).mp b
  refine ⟨x,z,⟨hx,fun h => (Nat.not_le_of_lt hxp) (Nat.le_of_dvd hx h),
    lt_of_lt_of_le hxp (Nat.le_mul_of_pos_right p hw),
    Nat.mul_lt_mul_of_pos_left hlt hp,?_⟩,link⟩
  apply (rat hp hx hw (by omega : 0 < z)).mpr
  rw [← mul_assoc, h, mul_add x w z,link]
  ring

theorem ordered {p u w : ℕ} (r : Row p u w) : OrderedTarget p := by
  obtain ⟨x,z,⟨hx,_,hy,hz,he⟩,_⟩ := forward r
  exact ⟨x,p*w,p*z,hx,hy,hz,he⟩

private theorem recover {p x w z u : ℕ} (s : Solution p x w z)
    (link : x*w = u*z) : 4*x*w = p*w+x+u := by
  obtain ⟨hx,_,hy,hz,he⟩ := s
  have hp := Nat.pos_of_mul_pos_right (by omega : 0 < p*w)
  have hw := Nat.pos_of_mul_pos_left (by omega : 0 < p*w)
  have hz' := Nat.pos_of_mul_pos_left (by omega : 0 < p*z)
  have h := (rat hp hx hw hz').mp he
  apply Nat.eq_of_mul_eq_mul_right hz'
  rw [mul_assoc (4*x),h,mul_add x w z,link]
  ring

theorem backward {p x w z : ℕ} (hp : Nat.Prime p) (s : Solution p x w z) :
    ∃ u : ℕ, Row p u w ∧ x*w = u*z := by
  obtain ⟨hx,nd,hy,hz,he⟩ := s
  have hw := Nat.pos_of_mul_pos_left (by omega : 0 < p*w)
  have hz' := Nat.pos_of_mul_pos_left (by omega : 0 < p*z)
  have h := (rat hp.pos hx hw hz').mp he
  have hd : x ∣ w*z := by
    apply (hp.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (dvd_mul_right x (w+z))).mp
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_left x 4) _
  have hl : z ∣ x*w := by
    apply (Nat.dvd_add_left (dvd_mul_left z x)).mp
    rw [← mul_add]
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_left z w) p)).mp
    rw [← h]
    exact dvd_mul_of_dvd_right (dvd_mul_left z w) _
  obtain ⟨u,hu⟩ := hl
  rw [mul_comm z] at hu
  have up := Nat.pos_of_mul_pos_right (hu ▸ Nat.mul_pos hx hw : 0 < u*z)
  have h1 := recover ⟨hx,nd,hy,hz,he⟩ hu
  have b := (orientation up hw h1 hu).mpr (Nat.lt_of_mul_lt_mul_left hz)
  have hs : u ∣ w^2 := by
    obtain ⟨A,hA⟩ := hd
    refine ⟨A,Nat.eq_of_mul_eq_mul_left hx ?_⟩
    calc
      _ = (x*w)*w := by ring
      _ = u*(w*z) := by rw [hu]; ring
      _ = _ := by rw [hA]; ring
  have h4 : p < 4*x := Nat.lt_of_mul_lt_mul_right (by omega : p*w < 4*x*w)
  let q := 4*x-p
  have hq : p+q = 4*x := by unfold q; omega
  have heq : p*w+q*w = p*w+x+u := by rw [← add_mul,hq,h1]
  have hdq : (4*w-1)*q+q = 4*(q*w) := by
    calc
      _ = (4*w-1+1)*q := by rw [add_mul,one_mul]
      _ = _ := by rw [show 4*w-1+1 = 4*w by omega]; ring
  exact ⟨u,⟨up,hw,b,hs,q,by omega⟩,hu⟩

abbrev Rows (p : ℕ) := {r : ℕ × ℕ // Row p r.1 r.2}
abbrev Solutions (p : ℕ) := {s : ℕ × ℕ × ℕ // Solution p s.1 s.2.1 s.2.2}

/-- A bijection with the row label and the endpoint preserved. -/
theorem equivalent {p : ℕ} (hp : Nat.Prime p) :
    ∃ e : Rows p ≃ Solutions p, ∀ r : Rows p,
      (e r).val.2.1 = r.val.2 ∧ (e r).val.1*r.val.2 = r.val.1*(e r).val.2.2 := by
  have fwd : ∀ r : Rows p, ∃ s : Solutions p,
      s.val.2.1 = r.val.2 ∧ s.val.1*r.val.2 = r.val.1*s.val.2.2 := by
    intro r
    obtain ⟨x,z,h,l⟩ := forward r.property
    exact ⟨⟨(x,r.val.2,z),h⟩,rfl,l⟩
  choose f hf using fwd
  have inj : Function.Injective f := by
    rintro ⟨⟨u,w⟩,hr⟩ ⟨⟨v,t⟩,ht⟩ eq
    have a := hf ⟨(u,w),hr⟩
    rw [eq] at a
    have b := hf ⟨(v,t),ht⟩
    generalize f ⟨(v,t),ht⟩ = s at a b
    obtain ⟨⟨x,y,z⟩,hx,_,hy,hz,_⟩ := s
    change y = w ∧ x*w = u*z at a
    change y = t ∧ x*t = v*z at b
    have : w = t := a.1.symm.trans b.1
    subst t
    change x < p*y at hy
    change p*y < p*z at hz
    have : u = v := Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_mul_pos_left (by omega : 0 < p*z)) (a.2.symm.trans b.2)
    subst v
    rfl
  have surj : Function.Surjective f := by
    rintro ⟨⟨x,w,z⟩,s⟩
    obtain ⟨u,hr,hl⟩ := backward hp s
    refine ⟨⟨(u,w),hr⟩,?_⟩
    have a := hf ⟨(u,w),hr⟩
    generalize f ⟨(u,w),hr⟩ = t at a ⊢
    obtain ⟨⟨x',w',z'⟩,s'⟩ := t
    change w' = w ∧ x'*w = u*z' at a
    obtain ⟨rfl,hl'⟩ := a
    have h := recover s hl
    have h' := recover s' hl'
    have hw : 0 < w' := hr.2.1
    change 4*x*w' = p*w'+x+u at h
    change 4*x'*w' = p*w'+x'+u at h'
    have hg : (4*w'-1)*x = (4*w'-1)*x' := by
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,
        show 4*w'*x = 4*x*w' by ring, show 4*w'*x' = 4*x'*w' by ring,h,h']
      omega
    have : x = x' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*w'-1) hg
    subst x'
    have : z = z' := Nat.eq_of_mul_eq_mul_left hr.1 (hl.symm.trans hl')
    subst z'
    rfl
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,hf⟩

#print axioms modulus
#print axioms orientation
#print axioms forward
#print axioms ordered
#print axioms backward
#print axioms equivalent
end ErdosStraus.Oriented
