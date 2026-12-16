import DivisorGrowth
import Mathlib.Data.Nat.ModEq

/-!
# Complementary divisors in the row with shift 143

For p + 143 = 144 V and p = 90 modulo 143, a failed row constrains
every divisor of V, its complement and the ratio of the two. A small
certificate for each excluded unit lifts back to two genuine divisors
of p * (36 * V). The kernel checks the certificates and the pruning
test on products of factors.
-/

namespace ErdosStraus.Row143

open ErdosStraus.Upstream ErdosStraus.DivisorGrowth

/-- All residue classes left by the three necessary tests. -/
def allowed : List ℕ :=
  [1, 29, 37, 41, 46, 58, 62, 63, 72, 82, 89, 90, 92, 116, 124, 126]

private abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ

/-- A code records a choice of pair, two divisors of 36 and two
exponents, each either 0 or 1, of the prime p. -/
private def entry : ℕ → Code
  | 2 => (2,4,3,0,0)
  | 3 => (0,9,1,1,0)
  | 4 => (0,4,3,0,1)
  | 5 => (1,3,2,1,0)
  | 6 => (0,9,2,1,0)
  | 7 => (2,1,36,0,0)
  | 8 => (0,2,3,0,1)
  | 9 => (0,3,1,1,0)
  | 10 => (1,3,1,1,0)
  | 12 => (0,4,9,0,1)
  | 14 => (2,1,1,0,0)
  | 15 => (1,9,2,1,0)
  | 16 => (0,1,3,0,1)
  | 17 => (1,1,3,1,0)
  | 18 => (0,3,2,1,0)
  | 19 => (0,1,6,1,0)
  | 20 => (1,6,1,1,0)
  | 21 => (2,4,9,0,0)
  | 23 => (0,3,4,0,1)
  | 24 => (0,2,9,0,1)
  | 25 => (0,4,9,1,0)
  | 27 => (0,1,1,1,0)
  | 28 => (2,1,4,0,0)
  | 30 => (1,9,1,1,0)
  | 31 => (2,9,4,0,0)
  | 32 => (0,1,6,0,1)
  | 34 => (1,2,3,1,0)
  | 35 => (0,4,3,0,0)
  | 36 => (0,3,4,1,0)
  | 38 => (0,1,12,1,0)
  | 40 => (1,1,12,1,0)
  | 42 => (2,1,9,0,0)
  | 43 => (2,9,1,0,0)
  | 45 => (2,3,4,0,0)
  | 47 => (0,3,2,0,0)
  | 48 => (0,1,9,0,1)
  | 49 => (0,1,36,0,1)
  | 50 => (0,2,9,1,0)
  | 51 => (1,1,1,1,0)
  | 53 => (0,1,1,0,1)
  | 54 => (0,1,2,1,0)
  | 56 => (0,4,3,1,0)
  | 57 => (0,1,18,1,0)
  | 59 => (1,2,9,1,0)
  | 60 => (1,18,1,1,0)
  | 61 => (1,1,36,1,0)
  | 64 => (0,1,12,0,1)
  | 67 => (0,2,9,0,0)
  | 68 => (1,4,3,1,0)
  | 69 => (0,1,4,0,1)
  | 70 => (0,2,3,0,0)
  | 71 => (0,2,1,0,0)
  | 73 => (0,18,1,1,0)
  | 74 => (1,3,4,1,0)
  | 75 => (2,1,9,0,0)
  | 76 => (0,6,1,1,0)
  | 79 => (0,9,4,0,0)
  | 80 => (1,1,6,1,0)
  | 81 => (0,1,3,1,0)
  | 83 => (0,3,2,0,1)
  | 84 => (2,1,36,0,0)
  | 85 => (0,2,1,1,0)
  | 86 => (2,9,4,0,0)
  | 87 => (2,9,1,0,0)
  | 93 => (2,1,4,0,0)
  | 94 => (0,3,4,0,0)
  | 95 => (0,3,1,0,0)
  | 96 => (0,1,18,0,1)
  | 97 => (1,1,2,1,0)
  | 98 => (0,2,1,0,1)
  | 100 => (0,1,9,1,0)
  | 101 => (1,1,9,1,0)
  | 102 => (1,2,1,1,0)
  | 103 => (0,9,4,0,1)
  | 105 => (0,4,9,0,0)
  | 106 => (0,1,2,0,1)
  | 107 => (0,1,36,0,0)
  | 108 => (0,1,4,1,0)
  | 109 => (2,4,9,0,0)
  | 111 => (0,9,2,0,0)
  | 112 => (0,2,3,1,0)
  | 113 => (0,3,1,0,1)
  | 114 => (0,1,36,1,0)
  | 115 => (2,1,4,0,0)
  | 118 => (1,4,9,1,0)
  | 119 => (0,6,1,0,0)
  | 120 => (1,1,4,1,0)
  | 122 => (1,1,18,1,0)
  | 123 => (0,9,2,0,1)
  | 125 => (0,1,18,0,0)
  | 127 => (0,9,1,0,0)
  | 128 => (0,6,1,0,1)
  | 129 => (2,1,1,0,0)
  | 131 => (0,1,12,0,0)
  | 133 => (0,9,1,0,1)
  | 134 => (0,1,9,0,0)
  | 135 => (0,18,1,0,0)
  | 136 => (2,1,36,0,0)
  | 137 => (0,1,6,0,0)
  | 138 => (0,18,1,0,1)
  | 139 => (0,1,4,0,0)
  | 140 => (0,1,3,0,0)
  | 141 => (0,1,2,0,0)
  | 142 => (0,1,1,0,0)
  | _ => (0,0,0,0,0)

private def check (x : ℕ) : Code → Bool
  | (e,a,b,i,j) => decide (a ∣ 36 ∧ b ∣ 36 ∧ i ≤ 1 ∧ j ≤ 1 ∧
      ((e = 0 ∧ 143 ∣ 90^i*a*x + 90^j*b) ∨
       (e = 1 ∧ 143 ∣ 90^i*a*90 + 90^j*b*x) ∨
       (e = 2 ∧ 143 ∣ 90^i*a*x*x + 90^j*b*90)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem certificates : ∀ x : Fin 143, x.val.Coprime 143 →
    x.val ∈ allowed ∨ check x.val (entry x.val) = true := by decide +kernel

variable {p V d f : ℕ}

/-- The modulus 144 is one modulo the shift. -/
theorem quotientResidue (row : p + 143 = 144*V) (res : p % 143 = 90) :
    V % 143 = 90 := by omega

private theorem unitOfProduct (prod : d*f = V) (res : V % 143 = 90) :
    d.Coprime 143 ∧ (d%143).Coprime 143 := by
  have h : d*(f*116) ≡ 1 [MOD 143] := by
    rw [← Nat.mul_assoc, prod]
    exact ((show V ≡ 90 [MOD 143] from res).mul_right 116).trans (by decide)
  exact ⟨Nat.coprime_of_mul_modEq_one _ h,
    Nat.coprime_of_mul_modEq_one _ (((Nat.mod_modEq d 143).mul_right _).trans h)⟩

private theorem factor {a i : ℕ} (da : a ∣ 36) (hi : i ≤ 1)
    (dv : d ∣ V) : p^i*a*d ∣ p*(36*V) := by
  have power : p^i ∣ p := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  rw [Nat.mul_assoc]
  exact mul_dvd_mul power (mul_dvd_mul da dv)

/-- A direct hit in this particular row, before using primality. -/
def PairHit (p V : ℕ) : Prop :=
  ∃ a b : ℕ, a ∣ p*(36*V) ∧ b ∣ p*(36*V) ∧ 143 ∣ a+b

theorem orderedOfPairHit (hp : p.Prime) (row : p + 143 = 144*V)
    (hit : PairHit p V) : OrderedTarget p := by
  obtain ⟨a,b,da,db,h⟩ := hit
  exact orderedOfPair hp (by omega) (by omega : 4*(36*V) = p+143) da db h

private theorem lift (row : p + 143 = 144*V)
    (res : p % 143 = 90) (prod : d*f = V) (code : Code)
    (valid : check (d%143) code = true) : PairHit p V := by
  obtain ⟨e,a,b,i,j⟩ := code
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨da,db,hi,hj,tests⟩ := valid
  have vh := quotientResidue row res
  have unit := (unitOfProduct prod vh).1.symm
  have hd : d ∣ V := ⟨f,prod.symm⟩
  have hf : f ∣ V := ⟨d,prod.symm.trans (Nat.mul_comm d f)⟩
  have R : 90 ≡ p [MOD 143] := (show p ≡ 90 [MOD 143] from res).symm
  have F : 90 ≡ d*f [MOD 143] := by
    rw [prod]
    exact (show V ≡ 90 [MOD 143] from vh).symm
  have X := Nat.mod_modEq d 143
  have P := (R.pow i).mul_right a
  have Q := (R.pow j).mul_right b
  have last : p^j*b ∣ p*(36*V) := by
    simpa using factor (p := p) db hj (one_dvd V)
  rcases tests with ⟨_,ok⟩ | ⟨_,ok⟩ | ⟨_,ok⟩
  · refine ⟨_,_,factor da hi hd,last,?_⟩
    exact (((P.mul X).add Q).dvd_iff (dvd_refl 143)).mp ok
  · refine ⟨_,_,factor da hi hf,last,?_⟩
    apply unit.dvd_of_dvd_mul_left
    have hit := (((P.mul F).add (Q.mul X)).dvd_iff (dvd_refl 143)).mp ok
    convert hit using 1
    rw [Nat.mul_add]
    ac_rfl
  · refine ⟨_,_,factor da hi hd,factor db hj hf,?_⟩
    apply unit.dvd_of_dvd_mul_left
    have hit := ((((P.mul X).mul X).add (Q.mul F)).dvd_iff (dvd_refl 143)).mp ok
    convert hit using 1
    rw [Nat.mul_add]
    ac_rfl

/-- This only uses the arithmetic of the row. -/
theorem hitOfDivisor (row : p + 143 = 144*V)
    (res : p % 143 = 90) (dv : d ∣ V) (bad : d%143 ∉ allowed) :
    PairHit p V := by
  obtain ⟨f,hf⟩ := dv
  have unit := (unitOfProduct hf.symm (quotientResidue row res)).2
  have cert := certificates ⟨d%143, Nat.mod_lt _ (by decide)⟩ unit
  exact lift row res hf.symm _ (cert.resolve_left bad)

/-- An excluded divisor gives the upstream strictly ordered target. -/
theorem orderedOfDivisor (hp : p.Prime) (row : p + 143 = 144*V)
    (res : p % 143 = 90) (dv : d ∣ V) (bad : d%143 ∉ allowed) :
    OrderedTarget p :=
  orderedOfPairHit hp row (hitOfDivisor row res dv bad)

theorem necessaryOfNoHit (row : p + 143 = 144*V)
    (res : p % 143 = 90) (miss : ¬ PairHit p V) (dv : d ∣ V) :
    d%143 ∈ allowed := by
  by_contra bad
  exact miss (hitOfDivisor row res dv bad)

/-- A failed row therefore restricts every divisor, with no bound on V. -/
theorem necessary (hp : p.Prime) (row : p + 143 = 144*V)
    (res : p % 143 = 90) (miss : ¬ OrderedTarget p) (dv : d ∣ V) :
    d%143 ∈ allowed := by
  by_contra bad
  exact miss (orderedOfDivisor hp row res dv bad)

/-! A factor may be a prime or a composite. Repeated factors are
allowed as long as their entire product divides V. -/

private def restrict (x : ℕ) (S : List ℕ) : List ℕ :=
  S.filter fun y => decide ((x*y)%143 ∈ S)

private def shape (P : List ℕ) : Bool :=
  decide (P.length ≤ 4 ∧ (P.length = 4 → P.Perm [37,37,58,72]))

private def tree : ℕ → List ℕ → List ℕ → Bool
  | 0, _, P => shape P
  | n+1, S, P => shape P && S.all fun x =>
      x == 1 || tree n (restrict x S) (P ++ [x])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem closedTree : tree 5 allowed [] = true := by decide +kernel

private theorem classify {n : ℕ} {S L P : List ℕ} (stop : tree n S P = true)
    (height : P.length + n = 5)
    (nontriv : ∀ x ∈ L, x%143 ≠ 1) (safe : ∀ d, d ∣ L.prod → d%143 ∈ S) :
    shape (P ++ L.map (·%143)) = true := by
  induction n generalizing L S P with
  | zero =>
    simp only [tree, shape, decide_eq_true_eq] at stop
    omega
  | succ n ih =>
    rw [tree, Bool.and_eq_true] at stop
    cases L with
    | nil => simpa using stop.1
    | cons x xs =>
      rw [List.prod_cons] at safe
      have hx := safe x (dvd_mul_right x xs.prod)
      have step := List.all_eq_true.mp stop.2 (x%143) hx
      have nx : x%143 ≠ 1 := nontriv x (by simp)
      simp only [Bool.or_eq_true, beq_iff_eq, nx, false_or] at step
      have next : ∀ d, d ∣ xs.prod → d%143 ∈ restrict (x%143) S := by
        intro d hd
        apply List.mem_filter.mpr
        refine ⟨safe d (dvd_mul_of_dvd_right hd x), ?_⟩
        have h := safe (x*d) (mul_dvd_mul_left x hd)
        rw [Nat.mul_mod] at h
        exact decide_eq_true h
      have ht : (P ++ [x%143]).length + n = 5 := by simp; omega
      simpa using ih step ht (fun t h => nontriv t (List.mem_cons_of_mem _ h)) next

/-- Four nonidentity factors, if present, have a unique multiset of
residues. Neither primality nor a complete factorization is needed. -/
theorem shapeOfNoHit (row : p + 143 = 144*V)
    (res : p % 143 = 90) (miss : ¬ PairHit p V)
    (L : List ℕ) (dv : L.prod ∣ V) (nontriv : ∀ x ∈ L, x%143 ≠ 1) :
    L.length ≤ 4 ∧ (L.length = 4 → (L.map (·%143)).Perm [37,37,58,72]) := by
  have h := classify closedTree (by decide) nontriv
    (fun _ hd => necessaryOfNoHit row res miss (hd.trans dv))
  simpa only [shape, List.nil_append, decide_eq_true_eq, List.length_map] using h

/-- Any different multiset of four nonidentity residues forces a hit. -/
theorem orderedOfFour (hp : p.Prime) (row : p + 143 = 144*V)
    (res : p % 143 = 90) (L : List ℕ) (dv : L.prod ∣ V)
    (nontriv : ∀ x ∈ L, x%143 ≠ 1) (four : L.length = 4)
    (diff : ¬ (L.map (·%143)).Perm [37,37,58,72]) : OrderedTarget p := by
  apply orderedOfPairHit hp row
  by_contra miss
  exact diff ((shapeOfNoHit row res miss L dv nontriv).2 four)

/-- No five factors with residue different from one can occur in the
quotient if the row tests all fail. This includes multiplicities. -/
theorem atMostFour (hp : p.Prime) (row : p + 143 = 144*V)
    (res : p % 143 = 90) (miss : ¬ OrderedTarget p)
    (L : List ℕ) (dv : L.prod ∣ V) (nontriv : ∀ x ∈ L, x%143 ≠ 1) :
    L.length ≤ 4 := by
  exact (shapeOfNoHit row res (fun hit => miss (orderedOfPairHit hp row hit))
    L dv nontriv).1

/-- In particular the five factors need not exhaust V. -/
theorem orderedOfFive (hp : p.Prime) (row : p + 143 = 144*V)
    (res : p % 143 = 90) (L : List ℕ) (dv : L.prod ∣ V)
    (nontriv : ∀ x ∈ L, x%143 ≠ 1) (five : 5 ≤ L.length) :
    OrderedTarget p := by
  by_contra miss
  exact (Nat.not_lt_of_ge (atMostFour hp row res miss L dv nontriv)) five

/-- Both progressions supply the row and the residue used above. -/
theorem parameters
    (branch : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921) :
    p + 143 = 144*((p+143)/144) ∧ p % 143 = 90 := by
  have h : p % 144 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 144 ∣ 3149546400)]
    rcases branch with h | h <;> rw [h]
  refine ⟨by omega, ?_⟩
  rw [← Nat.mod_mod_of_dvd p (by decide : 143 ∣ 3149546400)]
  rcases branch with h | h <;> rw [h]

/-- The unconditional lifting theorem for the double-negative progressions. -/
theorem orderedDoubleNegative (hp : p.Prime)
    (branch : p % 3149546400 = 209577601 ∨ p % 3149546400 = 2231917921)
    (L : List ℕ) (dv : L.prod ∣ (p+143)/144)
    (nontriv : ∀ x ∈ L, x%143 ≠ 1) (five : 5 ≤ L.length) :
    OrderedTarget p := by
  obtain ⟨row,res⟩ := parameters branch
  exact orderedOfFive hp row res L dv nontriv five

end ErdosStraus.Row143
