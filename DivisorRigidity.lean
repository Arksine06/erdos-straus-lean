import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigidity for two divisors modulo the preceding integer

Replacing the larger root in the symmetric quadratic preserves both
coefficients. The terminal equal pair forces the cofactor to be one.
-/

namespace ErdosStraus.DivisorRigidity

/-- Vieta descent on the larger entry of the pair. -/
theorem cofactorOne {E k B C : ℕ} (hE : 0 < E) (hk : 0 < k)
    (hC : 0 < C) (ord : C ≤ B)
    (eqn : B^2 + C^2 + k = (2+k*E)*B*C) : E = 1 := by
  induction B using Nat.strong_induction_on generalizing C with
  | h B ih =>
    rcases ord.eq_or_lt with heq | hlt
    · subst B
      have h : k * 1 = k * (E * C^2) := by nlinarith only [eqn]
      have h1 := Nat.eq_of_mul_eq_mul_left hk h
      have hle := Nat.le_mul_of_pos_right E (show 0 < C^2 by positivity)
      omega
    have hB : 0 < B := by omega
    have hlarge : B < (2+k*E)*C := by
      by_contra! h
      nlinarith only [eqn, Nat.mul_le_mul_left B h, hk, Nat.zero_le (C^2)]
    obtain ⟨X, hx⟩ := Nat.exists_eq_add_of_le hlarge.le
    have hX : 0 < X := by omega
    have hprod : B*X = C^2 + k := by
      nlinarith only [eqn, congrArg (fun z : ℕ => B*z) hx]
    have hgap : k*E*C ≤ B-C := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hlt)
      have hk' := Nat.le_mul_of_pos_right k (show 0 < E * C^2 by positivity)
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlt.le
      rw [hr] at eqn ⊢
      rw [Nat.add_sub_cancel_left]
      nlinarith only [eqn, hk']
    have hXC : X ≤ C := by
      rw [add_mul] at hx
      omega
    have next : C^2 + X^2 + k = (2+k*E)*C*X := by
      rw [hx]
      nlinarith only [hprod]
    exact ih C hlt hX hXC next

/-- Two distinct divisors whose squared difference is divisible by
`N - 1` are complementary. The strict order avoids natural subtraction
in the wrong direction. -/
theorem complementary {N d e : ℕ} (hN : 1 < N)
    (hd : d ∣ N) (he : e ∣ N) (ord : e < d)
    (sq : N-1 ∣ (d-e)^2) : d*e = N := by
  let h := Nat.gcd d e
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he (by omega)
  have hpos : 0 < h := Nat.gcd_pos_of_pos_right d hepos
  obtain ⟨B, C, cop, hb, hc⟩ := Nat.exists_coprime d e
  change d = B*h at hb
  change e = C*h at hc
  have hC : 0 < C := by
    by_contra! hz
    rw [show C = 0 by omega, zero_mul] at hc
    omega
  have hBC : C < B := by
    by_contra! hle
    have := Nat.mul_le_mul_right h hle
    omega
  have hg : h ∣ N := (Nat.gcd_dvd_left d e).trans hd
  have hcop : (N-1).Coprime h :=
    ((Nat.coprime_self_sub_left (show 1 ≤ N by omega)).mpr
      (Nat.coprime_one_left N)).of_dvd_right hg
  have reduced : N-1 ∣ (B-C)^2 := by
    apply (hcop.pow_right 2).dvd_of_dvd_mul_left
    rw [mul_comm, ← mul_pow, Nat.sub_mul, ← hb, ← hc]
    exact sq
  obtain ⟨R, hR⟩ := hg
  have hBR : B ∣ R := by
    apply Nat.dvd_of_mul_dvd_mul_left hpos
    rw [← hR, mul_comm, ← hb]
    exact hd
  have hCR : C ∣ R := by
    apply Nat.dvd_of_mul_dvd_mul_left hpos
    rw [← hR, mul_comm, ← hc]
    exact he
  obtain ⟨Q, hQ⟩ := cop.mul_dvd_of_dvd_of_dvd hBR hCR
  have factor : N = (h*Q)*B*C := by rw [hR, hQ]; ring
  have hE : 0 < h*Q := by
    by_contra! hz
    rw [show h*Q = 0 by omega, zero_mul, zero_mul] at factor
    omega
  obtain ⟨k, hk⟩ := reduced
  have hkpos : 0 < k := by
    have pos : 0 < (B-C)^2 := pow_pos (Nat.sub_pos_of_lt hBC) _
    rw [hk] at pos
    by_contra! hz
    rw [show k = 0 by omega, mul_zero] at pos
    omega
  have eqn : B^2 + C^2 + k = (2+k*(h*Q))*B*C := by
    have rel : (B-C)^2 + k = N*k := by
      rw [hk, ← add_one_mul, Nat.sub_add_cancel (show 1 ≤ N by omega)]
    rw [factor] at rel
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hBC.le
    rw [hr] at rel ⊢
    rw [Nat.add_sub_cancel_left] at rel
    nlinarith only [rel]
  have one := cofactorOne hE hkpos hC hBC.le eqn
  have h1 : h = 1 := Nat.eq_one_of_dvd_one ⟨Q, one.symm⟩
  rw [hb, hc, factor, one, h1]
  simp

/-- Symmetric version with the natural absolute difference. -/
theorem complementaryDist {N d e : ℕ} (hN : 1 < N)
    (hd : d ∣ N) (he : e ∣ N) (hne : d ≠ e)
    (sq : N-1 ∣ (Nat.dist d e)^2) : d*e = N := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Nat.dist_eq_sub_of_le h.le] at sq
    rw [mul_comm]
    exact complementary hN he hd h sq
  · rw [Nat.dist_eq_sub_of_le_right h.le] at sq
    exact complementary hN hd he h sq

/-- When the modulus squared is divisible by `N - 1`, a residue class
among divisors of `N` has at most one complementary pair. -/
theorem sharedClass {N M d e : ℕ} (hN : 1 < N)
    (hd : d ∣ N) (he : e ∣ N) (hm : N-1 ∣ M^2)
    (same : d ≡ e [MOD M]) : d = e ∨ d*e = N := by
  by_cases h : d = e
  · exact Or.inl h
  right
  apply complementaryDist hN hd he h
  apply hm.trans
  apply pow_dvd_pow_of_dvd
  rcases le_total d e with ord | ord
  · rw [Nat.dist_eq_sub_of_le ord]
    exact (Nat.modEq_iff_dvd' ord).mp same
  · rw [Nat.dist_eq_sub_of_le_right ord]
    exact (Nat.modEq_iff_dvd' ord).mp same.symm

/-- Two divisors on the small side cannot share such a residue class. -/
theorem smallInjective {N M d e : ℕ} (hN : 1 < N)
    (hd : d ∣ N) (he : e ∣ N) (hm : N-1 ∣ M^2)
    (sd : d^2 ≤ N) (se : e^2 ≤ N) (same : d ≡ e [MOD M]) : d = e := by
  rcases sharedClass hN hd he hm same with eq | prod
  · exact eq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · nlinarith only [prod, se, Nat.mul_lt_mul_of_pos_right h (show 0 < e by omega)]
  · nlinarith only [prod, sd, Nat.mul_lt_mul_of_pos_right h (show 0 < d by omega)]

end ErdosStraus.DivisorRigidity
