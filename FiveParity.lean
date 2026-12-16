import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Ring.Finset
import QuotientHit

/-!
# A parity collision over a prime cyclic group

Indices designate occurrences, so repeated steps can be chosen
independently. The prime-coordinate argument also works with colors
in any cancellative additive commutative monoid if the reserved color is not
annihilated by the prime.
-/

namespace ErdosStraus.FiveParity

open scoped Pointwise
open ErdosStraus.Upstream ErdosStraus.QuotientHit

section Sums

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- Every attainable coordinate sum, forgetting the color. -/
def sums (S : Finset ι) (x : ι → ZMod n) : Finset (ZMod n) :=
  S.powerset.image (fun T => ∑ j ∈ T, x j)

omit [DecidableEq ι] in
theorem memSums {S : Finset ι} {x : ι → ZMod n} {y : ZMod n} :
    y ∈ sums S x ↔ ∃ T ⊆ S, ∑ j ∈ T, x j = y := by
  simp only [sums, Finset.mem_image, Finset.mem_powerset]

private theorem step {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → ZMod n) :
    ({0,x i} : Finset (ZMod n)) + sums S x ⊆ sums (insert i S) x := by
  intro y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hy
  obtain ⟨T,hT,rfl⟩ := memSums.mp hb
  rcases Finset.mem_insert.mp ha with rfl | h
  · exact memSums.mpr ⟨T,hT.trans (Finset.subset_insert _ _),by rw [zero_add]⟩
  have eq := Finset.mem_singleton.mp h
  refine memSums.mpr ⟨insert i T,Finset.insert_subset_insert i hT,?_⟩
  rw [Finset.sum_insert (fun h => hi (hT h)),eq]

/-- Each nonzero step increases the number of attainable sums until
the whole prime cyclic group has been reached. -/
theorem sumsBound (hn : n.Prime) (S : Finset ι) (x : ι → ZMod n)
    (nz : ∀ i ∈ S, x i ≠ 0) :
    min n (S.card+1) ≤ (sums S x).card := by
  induction S using Finset.induction_on with
  | empty => simp [sums]
  | @insert i S hi ih =>
    have prior := ih (fun j hj => nz j (Finset.mem_insert_of_mem hj))
    have pos := hn.pos
    have hS : (sums S x).Nonempty := Finset.card_pos.mp (by omega)
    have pair : ({0,x i} : Finset (ZMod n)).card = 2 :=
      Finset.card_pair_eq_two_iff.mpr (Ne.symm (nz i (by simp)))
    have growth := ZMod.cauchy_davenport hn (Finset.card_pos.mp (by omega :
      0 < ({0,x i} : Finset (ZMod n)).card)) hS
    have sub := Finset.card_le_card (step hi x)
    rw [Finset.card_insert_of_notMem hi]
    omega

theorem allSums (hn : n.Prime) (S : Finset ι) (x : ι → ZMod n)
    (nz : ∀ i ∈ S, x i ≠ 0) (enough : n ≤ S.card+1) :
    ∀ y : ZMod n, ∃ T ⊆ S, ∑ j ∈ T, x j = y := by
  let _ : NeZero n := ⟨hn.ne_zero⟩
  have lb := sumsBound hn S x nz
  rw [min_eq_left enough] at lb
  have ub := (sums S x).card_le_univ
  have full : sums S x = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [ZMod.card] at ub ⊢
    omega)
  intro y
  apply memSums.mp
  rw [full]
  exact Finset.mem_univ _

/-- Reserve one step. If each sum had a unique color, following that
step n times would both preserve and change the color at zero. -/
theorem collision {A : Type*} [AddCancelCommMonoid A] (hn : n.Prime)
    (S : Finset ι) (x : ι → ZMod n) (color : ι → A)
    (enough : n ≤ S.card) (nz : ∀ j ∈ S, x j ≠ 0)
    {i : ι} (hi : i ∈ S) (marked : n • color i ≠ 0) :
    ∃ U ⊆ S, ∃ V ⊆ S, (∑ j ∈ U, x j) = ∑ j ∈ V, x j ∧
      (∑ j ∈ U, color j) ≠ ∑ j ∈ V, color j := by
  have size : n ≤ (S.erase i).card+1 := by
    rw [Finset.card_erase_of_mem hi]
    omega
  have full := allSums hn (S.erase i) x
    (fun j hj => nz j (Finset.mem_of_mem_erase hj)) size
  choose T sub coord using full
  let f : ZMod n → A := fun y => ∑ j ∈ T y, color j
  have within (y : ZMod n) : T y ⊆ S := (sub y).trans (Finset.erase_subset _ _)
  by_contra fail
  have shift (y : ZMod n) : f (y+x i) = f y + color i := by
    have no : i ∉ T y := fun h => Finset.notMem_erase _ _ (sub y h)
    have eq : (∑ j ∈ T (y+x i), color j) = ∑ j ∈ insert i (T y), color j := by
      by_contra ne
      apply fail
      refine ⟨_,within (y+x i),_,Finset.insert_subset hi (within y),?_,ne⟩
      rw [Finset.sum_insert no,coord,coord,add_comm]
    simpa only [f,Finset.sum_insert no,add_comm] using eq
  have walk (k : ℕ) : f (k • x i) = f 0 + k • color i := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,succ_nsmul,shift,ih,add_assoc]
  have close : n • x i = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have eq := walk n
  rw [close] at eq
  exact marked (add_left_cancel (show f 0 + n • color i = f 0 + 0 by rw [← eq,add_zero]))

/-- A neutral step must have nonzero coordinate. A colored step of
coordinate zero already collides with the empty subset by itself. -/
theorem fiveParity (S : Finset ι) (x : ι → ZMod 5) (color : ι → ZMod 2)
    (enough : 5 ≤ S.card) (neutral : ∀ j ∈ S, color j = 0 → x j ≠ 0)
    (marked : ∃ i ∈ S, color i ≠ 0) :
    ∃ U ⊆ S, ∃ V ⊆ S, (∑ j ∈ U, x j) = ∑ j ∈ V, x j ∧
      (∑ j ∈ U, color j) ≠ ∑ j ∈ V, color j := by
  by_cases nz : ∀ j ∈ S, x j ≠ 0
  · obtain ⟨i,hi,mark⟩ := marked
    apply collision (by decide : Nat.Prime 5) S x color enough nz hi
    rw [nsmul_eq_mul,show ((5 : ℕ) : ZMod 2) = 1 by decide,one_mul]
    exact mark
  push Not at nz
  obtain ⟨j,hj,zero⟩ := nz
  refine ⟨{j},Finset.singleton_subset_iff.mpr hj,∅,Finset.empty_subset _,?_,?_⟩
  · simp [zero]
  · simpa using (show color j ≠ 0 from fun h => neutral j hj h zero)

end Sums

section Reserve

/-- The reserve consists of five powers of 6 and their translates
by the involution 2176. These are explicit divisors, not just units. -/
theorem reserve (a : ZMod 5) (b : ZMod 2) :
    ∃ u v : ℕ, u ∣ 72072 ∧ v ∣ 72072 ∧
      (6 : ZMod 7775)^a.val*2176^b.val*v = u := by
  have ha := a.val_lt
  have hb := b.val_lt
  rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 by omega)
    with e | e | e | e | e <;>
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with f | f <;> rw [e,f]
  · exact ⟨1,1,by decide,by decide,by decide⟩
  · exact ⟨143,168,by decide,by decide,by decide⟩
  · exact ⟨6,1,by decide,by decide,by decide⟩
  · exact ⟨143,28,by decide,by decide,by decide⟩
  · exact ⟨36,1,by decide,by decide,by decide⟩
  · exact ⟨7,1287,by decide,by decide,by decide⟩
  · exact ⟨1,36,by decide,by decide,by decide⟩
  · exact ⟨14,429,by decide,by decide,by decide⟩
  · exact ⟨1,6,by decide,by decide,by decide⟩
  · exact ⟨28,143,by decide,by decide,by decide⟩

/-- The reserve removes both extra coordinates from a negative
ratio represented by divisors of a subfactor of F. -/
theorem orderedOfReserved {p F N : ℕ} (hp : p.Prime) (row : 4*(72072*F) = p+7775)
    (budget : N ∣ F) {z : (ZMod 7775)ˣ} (actual : Ratio N z)
    (a : ZMod 5) (b : ZMod 2)
    (neg : (z : ZMod 7775) = -(6^a.val*2176^b.val)) :
    OrderedTarget p := by
  obtain ⟨u,v,du,dv,eq⟩ := reserve a b
  obtain ⟨x,y,⟨A,dA,hA⟩,⟨B,dB,hB⟩,quot⟩ := actual
  have cast : (A : ZMod 7775) = (z : ZMod 7775)*B := by
    rw [hA,hB,div_eq_iff_eq_mul.mp quot,Units.val_mul]
  have hit : 7775 ∣ v*A+u*B := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      cast,neg,← eq]
    ring
  have into : 72072*F ∣ p*(72072*F) := Nat.dvd_mul_left _ _
  exact ErdosStraus.DivisorGrowth.orderedOfPair hp (by omega) row
    ((mul_dvd_mul dv (dA.trans budget)).trans into)
    ((mul_dvd_mul du (dB.trans budget)).trans into) hit

end Reserve

section Blocks

variable {ι : Type*} [DecidableEq ι] {s : ℕ}

private theorem ratioOne (B : ℕ) : Ratio B (1 : (ZMod s)ˣ) := by
  have rep : Represented B (1 : (ZMod s)ˣ) := ⟨1,one_dvd _,by simp⟩
  exact ⟨1,1,rep,rep,by simp⟩

private theorem ratioInv {B : ℕ} {z : (ZMod s)ˣ} (h : Ratio B z) :
    Ratio B z⁻¹ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha,by simp⟩

/-- Common indices cancel before their factor budgets are used.
Each index contributes its ratio, its inverse, or the identity. -/
theorem ratioOfSubsets (S U V : Finset ι) (u : U ⊆ S) (v : V ⊆ S)
    (stock : ι → ℕ) (z : ι → (ZMod s)ˣ)
    (supply : ∀ i ∈ S, Ratio (stock i) (z i)) :
    Ratio (∏ i ∈ S, stock i) ((∏ i ∈ U, z i)/(∏ i ∈ V, z i)) := by
  let f := fun i => (if i ∈ U then z i else 1)/(if i ∈ V then z i else 1)
  have single (i) (hi : i ∈ S) : Ratio (stock i) (f i) := by
    by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;> simp only [f,hu,hv,if_true,
      if_false,div_self',div_one,one_div]
    · exact ratioOne _
    · exact supply i hi
    · exact ratioInv (supply i hi)
    · exact ratioOne _
  have full : Ratio (∏ i ∈ S, stock i) (∏ i ∈ S, f i) := by
    clear supply u v
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact ratioOne _
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact ratioMul (single _ (by simp)) (ih (fun j hj => single j (by simp [hj])))
  dsimp only [f] at full
  rw [Finset.prod_div_distrib,← Finset.prod_filter,← Finset.prod_filter,
    Finset.filter_mem_eq_of_subset u,Finset.filter_mem_eq_of_subset v] at full
  exact full

end Blocks

section Coordinates

/-- The generator 2851 is 1 modulo 25 and its fourth power is 6
modulo 311. Thus x is the difference of the two fourth-power digits.
The last two coordinates are absorbed by the reserve. -/
def code (color : ZMod 2) (x a : ZMod 5) (b : ZMod 2) : ZMod 7775 :=
  (-1)^color.val*2851^x.val*6^a.val*2176^b.val

private theorem powDigit {n : ℕ} [NeZero n] {g : ZMod 7775}
    (period : g^n = 1) (x y : ZMod n) :
    g^(x+y).val = g^x.val*g^y.val := by
  rw [ZMod.val_add,← pow_add]
  have reduce (m : ℕ) : g^(m%n) = g^m := by
    calc
      _ = g^(m%n+n*(m/n)) := by rw [pow_add,pow_mul,period,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  exact reduce _

theorem codeAdd (i j : ZMod 2) (x y a b : ZMod 5) (h k : ZMod 2) :
    code (i+j) (x+y) (a+b) (h+k) = code i x a h * code j y b k := by
  unfold code
  rw [powDigit (by decide : (-1 : ZMod 7775)^2 = 1) i j,
    powDigit (by decide : (2851 : ZMod 7775)^5 = 1) x y,
    powDigit (by decide : (6 : ZMod 7775)^5 = 1) a b,
    powDigit (by decide : (2176 : ZMod 7775)^2 = 1) h k]
  ring

private theorem opposite {u v : (ZMod 7775)ˣ}
    {i j : ZMod 2} {x y a b : ZMod 5} {h k : ZMod 2}
    (hu : (u : ZMod 7775) = code i x a h) (hv : (v : ZMod 7775) = code j y b k)
    (eq : x = y) (ne : i ≠ j) :
    ((u/v : (ZMod 7775)ˣ) : ZMod 7775) = -(6^(a-b).val*2176^(h-k).val) := by
  have flip : 1+j = i :=
    (by decide : ∀ i j : ZMod 2, i ≠ j → 1+j = i) i j ne
  have factor : code 1 0 (a-b) (h-k) = -(6^(a-b).val*2176^(h-k).val) := by
    unfold code
    rw [show (1 : ZMod 2).val = 1 by decide,ZMod.val_zero,pow_one,pow_zero]
    ring
  apply (Units.mul_left_inj v).mp
  rw [← Units.val_mul,div_mul_cancel,hu,hv,← factor,← codeAdd,
    flip,zero_add,sub_add_cancel,sub_add_cancel,eq]

variable {ι : Type*} [DecidableEq ι]

private theorem productCode (S : Finset ι) (z : ι → (ZMod 7775)ˣ)
    (x a : ι → ZMod 5) (color b : ι → ZMod 2)
    (labels : ∀ i ∈ S, (z i : ZMod 7775) = code (color i) (x i) (a i) (b i)) :
    ((∏ i ∈ S, z i : (ZMod 7775)ˣ) : ZMod 7775) =
      code (∑ i ∈ S, color i) (∑ i ∈ S, x i) (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simp [code]
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,Units.val_mul]
    rw [labels i (by simp),ih (fun j hj => labels j (by simp [hj])),codeAdd]

/-- Five independent labeled steps, including one colored step, give
strictly ordered denominators. The block product pays for all
occurrences. Coordinates may repeat at different indices. -/
theorem orderedOfFive {p F : ℕ} (hp : p.Prime) (row : 4*(72072*F) = p+7775)
    (S : Finset ι) (stock : ι → ℕ) (z : ι → (ZMod 7775)ˣ)
    (x a : ι → ZMod 5) (color b : ι → ZMod 2)
    (budget : (∏ i ∈ S, stock i) ∣ F)
    (supply : ∀ i ∈ S, Ratio (stock i) (z i))
    (labels : ∀ i ∈ S, (z i : ZMod 7775) = code (color i) (x i) (a i) (b i))
    (enough : 5 ≤ S.card) (neutral : ∀ j ∈ S, color j = 0 → x j ≠ 0)
    (marked : ∃ i ∈ S, color i ≠ 0) : OrderedTarget p := by
  obtain ⟨U,hu,V,hv,eq,ne⟩ := fiveParity S x color enough neutral marked
  have left := productCode U z x a color b (fun i hi => labels i (hu hi))
  have right := productCode V z x a color b (fun i hi => labels i (hv hi))
  have actual := ratioOfSubsets S U V hu hv stock z supply
  exact orderedOfReserved hp row budget actual _ _ (opposite left right eq ne)

end Coordinates

end ErdosStraus.FiveParity
