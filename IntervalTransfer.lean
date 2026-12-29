import KRKResidue
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Signed finite transfer

A congruence class has discrepancy at most one on a translated interval.
This gives an error of at most the number of terms for any signed expansion
with coefficients bounded by one. No size relation between the common
period and the interval is needed.
-/

namespace ErdosStraus.IntervalTransfer

open Finset

/-- Count a residue class on the integers in (X,X+N]. -/
def hits (X N q a : ℕ) : ℕ :=
  ((Ioc X (X+N)).filter fun n => n ≡ a [MOD q]).card

/-- Translate the interval to start at 1, moving the residue with it. -/
theorem translate (X N q a : ℕ) (hq : 0 < q) :
    ∃ b, hits X N q a = ((Icc 1 N).filter fun n => n ≡ b [MOD q]).card := by
  let b := a+X*q-X
  have hab : X+b ≡ a [MOD q] := by
    have h : X ≤ X*q := Nat.le_mul_of_pos_right X hq
    rw [show X+b = a+X*q by unfold b; omega]
    simp [Nat.ModEq, Nat.add_mod]
  refine ⟨b,?_⟩
  unfold hits
  symm
  apply card_bij (fun n _ => X+n)
  · intro n hn
    obtain ⟨h,hn⟩ := mem_filter.mp hn
    rw [mem_Icc] at h
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),(hn.add_left X).trans hab⟩
  · intro n _ m _ h
    omega
  · intro n hn
    obtain ⟨h,hn⟩ := mem_filter.mp hn
    rw [mem_Ioc] at h
    refine ⟨n-X,mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩,by omega⟩
    apply Nat.ModEq.add_left_cancel' X
    rw [Nat.add_sub_of_le h.1.le]
    exact hn.trans hab.symm

/-- Bounds by whole blocks. At a full period the bounds coincide. -/
theorem blocks (X N q a K : ℕ) (hq : 0 < q) (hK : N ≤ K*q) :
    N/q ≤ hits X N q a ∧ hits X N q a ≤ K := by
  obtain ⟨b,e⟩ := translate X N q a hq
  rw [e]
  refine ⟨KRKResidue.positive_residue_lower N q b hq,?_⟩
  have ub := card_le_card_of_injOn (s := (Icc 1 N).filter fun n => n ≡ b [MOD q])
      (t := range K) (fun n => (n-1)/q) (by
    intro n hn
    have h := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))) (by
    intro n hn m hm eq
    obtain ⟨h,hn⟩ := mem_filter.mp hn
    obtain ⟨g,hm⟩ := mem_filter.mp hm
    rw [mem_Icc] at h g
    have res : n-1 ≡ m-1 [MOD q] := by
      apply Nat.ModEq.add_left_cancel' 1
      rw [Nat.add_sub_of_le h.1, Nat.add_sub_of_le g.1]
      exact hn.trans hm.symm
    have eq' : (n-1)/q = (m-1)/q := eq
    have k := Nat.mod_add_div (n-1) q
    rw [show (n-1)%q = (m-1)%q from res,eq',Nat.mod_add_div] at k
    omega)
  simpa using ub

/-- One class, compared with its mean on any common period. -/
theorem discrepancy (X N q a P : ℕ) (hq : 0 < q) (hp : 0 < P) (hd : q ∣ P) :
    |(hits X N q a : ℝ) - (N : ℝ) / P * hits 0 P q a| ≤ 1 := by
  have pd := Nat.div_mul_cancel hd
  obtain ⟨le,ge⟩ := blocks 0 P q a (P/q) hq pd.ge
  have full : (hits 0 P q a : ℝ) * q = P := by
    exact_mod_cast (show hits 0 P q a * q = P by rwa [le.antisymm ge] at pd)
  have unit : (N : ℝ) / P * hits 0 P q a = (N : ℝ)/q := by
    field_simp
    nlinarith [congrArg (fun r : ℝ => (N : ℝ)*r) full]
  rw [unit]
  have ub : N < (N/q+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (by omega)
  obtain ⟨h,g⟩ := blocks X N q a (N/q+1) hq ub.le
  have lo : ((N/q : ℕ) : ℝ) ≤ (N : ℝ)/q :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N q)
  have hi : (N : ℝ)/q < ((N/q : ℕ) : ℝ)+1 :=
    (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast ub)
  have l : ((N/q : ℕ) : ℝ) ≤ hits X N q a := by exact_mod_cast h
  have u : (hits X N q a : ℝ) ≤ ((N/q : ℕ) : ℝ)+1 := by exact_mod_cast g
  rw [abs_le]
  constructor <;> linarith

/-- Transfer a signed expansion term by term. Repeated congruence classes
are allowed. An inconsistent system contributes zero. -/
theorem signed {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → ℕ → Prop)
    [∀ i, DecidablePred (F i)] (X N P : ℕ) (hp : 0 < P)
    (hc : ∀ i ∈ s, |c i| ≤ 1)
    (hF : ∀ i ∈ s, (∀ n, ¬ F i n) ∨
      ∃ q a, 0 < q ∧ q ∣ P ∧ ∀ n, F i n ↔ n ≡ a [MOD q]) :
    |(∑ n ∈ Ioc X (X+N), ∑ i ∈ s, if F i n then c i else 0) -
      (N : ℝ) / P * (∑ n ∈ Ioc 0 P, ∑ i ∈ s, if F i n then c i else 0)| ≤ s.card := by
  rw [sum_comm, sum_comm (s := Ioc 0 P), mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  suffices ∀ i ∈ s, |(∑ n ∈ Ioc X (X+N), if F i n then c i else 0) -
      (N : ℝ) / P * (∑ n ∈ Ioc 0 P, if F i n then c i else 0)| ≤ 1 by
    exact (sum_le_sum this).trans (by simp)
  intro i hi
  rcases hF i hi with no | ⟨q,a,hq,hd,e⟩
  · simp [no]
  · have f (u v : ℕ) : (∑ n ∈ Ioc u (u+v), if F i n then c i else 0) =
        (hits u v q a : ℝ) * c i := by
      simp_rw [e]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    have fp := f 0 P
    rw [zero_add] at fp
    rw [f, fp, ← mul_assoc, ← sub_mul, abs_mul]
    exact (mul_le_mul (discrepancy X N q a P hq hp hd) (hc i hi)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Use actual intersections of congruences as the terms in the expansion.
The moduli within one term need not be pairwise coprime. -/
theorem systems {ι κ : Type*} (s : Finset ι) (c : ι → ℝ) (J : ι → Finset κ)
    (d a : ι → κ → ℕ) (X N P : ℕ) (hp : 0 < P)
    (hc : ∀ i ∈ s, |c i| ≤ 1)
    (hd : ∀ i ∈ s, ∀ j ∈ J i, d i j ∣ P) :
    |(∑ n ∈ Ioc X (X+N), ∑ i ∈ s, if ∀ j ∈ J i, n ≡ a i j [MOD d i j] then c i else 0) -
      (N : ℝ) / P * (∑ n ∈ Ioc 0 P, ∑ i ∈ s,
        if ∀ j ∈ J i, n ≡ a i j [MOD d i j] then c i else 0)| ≤ s.card := by
  apply signed s c (fun i n => ∀ j ∈ J i, n ≡ a i j [MOD d i j]) X N P hp hc
  intro i hi
  by_cases ex : ∃ b : ℕ, ∀ j ∈ J i, b ≡ a i j [MOD d i j]
  · obtain ⟨b,hb⟩ := ex
    have dvd : (J i).lcm (d i) ∣ P := lcm_dvd (hd i hi)
    refine Or.inr ⟨_,b,Nat.pos_of_dvd_of_pos dvd hp,dvd,?_⟩
    intro n
    constructor
    · intro hn
      rcases le_total n b with h | h
      · exact (Nat.modEq_iff_dvd' h).mpr (lcm_dvd fun j hj =>
          (Nat.modEq_iff_dvd' h).mp ((hn j hj).trans (hb j hj).symm))
      · exact ((Nat.modEq_iff_dvd' h).mpr (lcm_dvd fun j hj =>
          (Nat.modEq_iff_dvd' h).mp ((hb j hj).trans (hn j hj).symm))).symm
    · exact fun hn j hj => (hn.of_dvd (dvd_lcm hj)).trans (hb j hj)
  · exact Or.inl fun n hn => ex ⟨n,hn⟩

end ErdosStraus.IntervalTransfer
