import SourceLift

/-! An explicit row at shift three retaining any pair of positive labels.
The remaining theorems give sufficient target tests after choosing the
labels. No assertion that every prime has a successful choice is made.
-/

namespace ErdosStraus.FixedRowThree
open ErdosStraus.Universal ErdosStraus.Upstream ErdosStraus.SourceLift

private theorem chooseLabels {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    ∃ g u v B C : ℕ, (g = 1 ∨ g = 3) ∧ 0 < u ∧ 0 < v ∧ v ≤ 3 ∧
      0 < B ∧ 0 < C ∧ r = g*u ∧ u + v = 3*B ∧ v*C = 2*g*s := by
  obtain ⟨g, u, hg, hu, hgu, hdiv⟩ :
      ∃ g u : ℕ, (g = 1 ∨ g = 3) ∧ 0 < u ∧ r = g*u ∧
        (u % 3 = 0 → g = 3) := by
    by_cases h : r % 3 = 0
    · exact ⟨3, r/3, Or.inr rfl, by omega, by omega, fun _ => rfl⟩
    · exact ⟨1, r, Or.inl rfl, hr, by omega, fun e => (h e).elim⟩
  have gp : 0 < g := by omega
  by_cases h : u % 3 = 0
  · have e := hdiv h
    refine ⟨g,u,3,u/3+1,2*s,hg,hu,by decide,by decide,by omega,by positivity,
      hgu,by omega,?_⟩
    rw [e]
    ring
  by_cases h' : u % 3 = 1
  · refine ⟨g,u,2,u/3+1,g*s,hg,hu,by decide,by decide,by omega,by positivity,
      hgu,by omega,?_⟩
    ring
  refine ⟨g,u,1,u/3+1,2*g*s,hg,hu,by decide,by decide,by omega,by positivity,
    hgu,by omega,?_⟩
  ring

private theorem smaller {n C u v B : ℕ} (hn : 3 ≤ n)
    (hc : 0 < C) (hu : 0 < u) (sum : u+v = 3*B) :
    C*u*v < n*C*u*B := by
  have bound : v < n*B := by
    have := Nat.mul_le_mul_right B hn
    omega
  calc
    _ < C*u*(n*B) := Nat.mul_lt_mul_of_pos_left bound (Nat.mul_pos hc hu)
    _ = _ := by ring

/-- The source denominators determine the ratio u/v. To read r, try the
two choices for g, the three choices for v and both denominator orders. -/
theorem labelSource {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    ∃ g u v B C y z : ℕ, (g = 1 ∨ g = 3) ∧ 0 < v ∧ v ≤ 3 ∧
      r = g*u ∧ 3*B ≤ r+3 ∧ u+v = 3*B ∧ C*u*v = 2*r*s ∧
      y = (8*r*s-3)*C*u*B ∧ z = (8*r*s-3)*C*v*B ∧ v*y = u*z ∧
      2*r*s < y ∧ 2*r*s < z ∧
      4*(2*r*s) = (8*r*s-3)+3 ∧ Decomposition (8*r*s-3) (2*r*s) y z := by
  obtain ⟨g,u,v,B,C,hg,hu,hv,hv',hB,hC,hgu,hB',hC'⟩ := chooseLabels hr hs
  have hle : u ≤ r := by rcases hg with e | e <;> rw [e] at hgu <;> omega
  have hw : C*u*v = 2*r*s := by
    calc
      _ = u*(v*C) := by ring
      _ = _ := by rw [hC', hgu]; ring
  have hpos := Nat.mul_pos hr hs
  have hn : 3 ≤ 8*r*s-3 := by rw [Nat.mul_assoc]; omega
  have hN : 0 < 8*r*s-3 := by omega
  have hx : 4*(2*r*s) = (8*r*s-3)+3 := by
    rw [Nat.mul_assoc 8, Nat.mul_assoc 2]
    omega
  refine ⟨g,u,v,B,C,_,_,hg,hv,hv',hgu,by omega,hB',hw,rfl,rfl,by ring,?_,?_,hx,
    by positivity,by positivity,by positivity,?_⟩
  · rw [← hw]
    exact smaller hn hC hu hB'
  · rw [← hw, show C*u*v = C*v*u by ring]
    exact smaller hn hC hv (by rw [Nat.add_comm, hB'])
  rw [← hw] at hx ⊢
  generalize 8*r*s-3 = n at hx ⊢
  have he : 4*C*u*v*B = n*B+(u+v) := by
    rw [hB']
    calc
      _ = 4*(C*u*v)*B := by ring
      _ = _ := by rw [hx]; ring
  calc
    _ = n^2*C^2*u*v*B*(4*C*u*v*B) := by ring
    _ = _ := by rw [he]; ring

/-- The divisor d of p*a+b gives an ordered target if both quotients
T and c are positive integers. -/
theorem orderedOfFirst {p a b c d T : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ht : 0 < T)
    (sum : a+d = b*T) (hit : 4*c*a*d = p*T+1) : OrderedTarget p := by
  exact (show Row p c a d b T 1 from
    ⟨hc,ha,hd,hb,ht,sum,Or.inl ⟨rfl,hit⟩⟩).ordered hp h4

/-- A positive Q dividing p+4ca^2 yields the second pattern from
4ca dividing Q+1. Positivity of the new endpoint follows automatically. -/
theorem orderedOfSecond {p a c Q b T : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    (ha : 0 < a) (hc : 0 < c) (hit : Q*T = p+4*c*a^2)
    (step : 4*c*a*b = Q+1) : OrderedTarget p := by
  have pp := hp.pos
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, Nat.mul_zero] at step
    omega
  have ht : 0 < T := by
    by_contra! h
    rw [show T = 0 by omega, Nat.mul_zero] at hit
    omega
  have he : 4*c*a*(b*T) = 4*c*a*a+(p+T) := by
    calc
      _ = (4*c*a*b)*T := by ring
      _ = _ := by rw [step, Nat.add_mul,hit]; ring
  have hlt : a < b*T := Nat.lt_of_mul_lt_mul_left
    (show 4*c*a*a < 4*c*a*(b*T) by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
  have hdpos : 0 < d := by omega
  rw [hd, Nat.mul_add] at he
  exact (show Row p c a d b T T from
    ⟨hc,ha,hdpos,hb,ht,hd.symm,Or.inr ⟨rfl,by omega⟩⟩).ordered hp h4

section Factor

variable {p k a c Q D : ℕ}

private theorem positiveLabels {w : ℕ} (hw : 0 < w) (prod : Q*D = p*k+a)
    (step : 4*c*a*k = w+Q) : 0 < a ∧ 0 < k ∧ 0 < c ∧ 0 < D := by
  have allpos : 0 < 4*c*a*k := by omega
  have ha := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right allpos)
  have h4c := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right allpos)
  exact ⟨ha, Nat.pos_of_mul_pos_left allpos, Nat.pos_of_mul_pos_left h4c,
    Nat.pos_of_mul_pos_left (show 0 < Q*D by omega)⟩

/-- The first exit needs no coprimality and no upper bound on Q. -/
theorem firstFromProduct (hp : 0 < p) (prod : Q*D = p*k+a)
    (step : 4*c*a*k = p+Q) :
    Decomposition p (c*k*a) (c*D*a) (p*c*k*D) := by
  obtain ⟨ha,hk,hc,hd⟩ := positiveLabels hp prod step
  have eq : 4*c*a*k*D = p*(k+D)+a := by
    rw [step, Nat.add_mul, prod]
    ring
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = p*c^2*k*D*a*(4*c*a*k*D) := by ring
    _ = _ := by rw [eq]; ring

/-- The second exit uses the same product but the complementary shift. -/
theorem secondFromProduct (hp : 0 < p) (prod : Q*D = p*k+a)
    (step : 4*c*a*k = 1+Q) :
    Decomposition p (c*a*D) (p*c*a*k) (p*c*D*k) := by
  obtain ⟨ha,hk,hc,hd⟩ := positiveLabels (by decide : 0 < 1) prod step
  have eq : 4*c*a*k*D = p*k+a+D := by
    rw [step, Nat.add_mul, prod]
    ring
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = p^2*c^2*a*D*k*(4*c*a*k*D) := by ring
    _ = _ := by rw [eq]; ring

/-- For a prime one modulo four, either product certificate gives
strictly increasing denominators and the upstream equality in Q. -/
theorem orderedFromProduct (hp : p.Prime) (h4 : p % 4 = 1)
    (prod : Q*D = p*k+a) (step : 4*c*a*k = p+Q ∨ 4*c*a*k = 1+Q) :
    OrderedTarget p := by
  apply (strictIffOrderedTarget hp.pos).mp
  rcases step with h | h
  · exact ErdosStraus.Order.strictOfPrimeDivisors h4 hp.eq_one_or_self_of_dvd
      (firstFromProduct hp.pos prod h)
  · exact ErdosStraus.Order.strictOfPrimeDivisors h4 hp.eq_one_or_self_of_dvd
      (secondFromProduct hp.pos prod h)

/-- Divisibility certificates before extracting either quotient. -/
theorem orderedOfEitherFactor (hp : p.Prime) (h4 : p % 4 = 1)
    (hq : Q ∣ p*k+a) (hit : 4*(a*k) ∣ p+Q ∨ 4*(a*k) ∣ 1+Q) :
    OrderedTarget p := by
  obtain ⟨D,hD⟩ := hq
  rcases hit with ⟨c,h⟩ | ⟨c,h⟩
  · exact orderedFromProduct (c := c) hp h4 hD.symm (Or.inl (by rw [h]; ring))
  · exact orderedFromProduct (c := c) hp h4 hD.symm (Or.inr (by rw [h]; ring))

/-- For odd label product and Q three modulo four the test only needs
the odd modulus a*k. -/
theorem orderedOfOddLabels (hp : p.Prime) (h4 : p % 4 = 1)
    (hq : Q ∣ p*k+a) (hQ : Q % 4 = 3) (odd : (a*k) % 2 = 1)
    (hit : a*k ∣ p+Q ∨ a*k ∣ 1+Q) : OrderedTarget p := by
  have h2 : Nat.Coprime 2 (a*k) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop : Nat.Coprime 4 (a*k) := h2.mul_left h2
  apply orderedOfEitherFactor hp h4 hq
  rcases hit with h | h
  · exact Or.inl (hcop.mul_dvd_of_dvd_of_dvd (by omega) h)
  · exact Or.inr (hcop.mul_dvd_of_dvd_of_dvd (by omega) h)

end Factor

section FixedRatio

private theorem extractFactor {m n c t z : ℕ}
    (hn : 0 < n) (hc : 0 < c) (div : c ∣ t)
    (bal : 4*m*c*t = n*c+z*t) :
    ∃ Q, Q ∣ n ∧ 4*m ∣ z+Q := by
  obtain ⟨d, rfl⟩ := div
  have eq : 4*m*c*d = n+z*d := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      _ = 4*m*c*(c*d) := by ring
      _ = _ := by rw [bal]; ring
  have lt : z < 4*m*c := Nat.lt_of_mul_lt_mul_right
    (show z*d < 4*m*c*d by omega)
  obtain ⟨Q,hQ⟩ := Nat.exists_eq_add_of_le lt.le
  rw [hQ, Nat.add_mul] at eq
  exact ⟨Q, ⟨d, by omega⟩, ⟨c,hQ.symm⟩⟩

/-- Keeping two denominators in a fixed primitive ratio forces one of
the two divisor tests. The divisor may range over the full integer p*k+a. -/
theorem factorOfFixedRatio {p a k x t : ℕ} (hp : p.Prime)
    (cop : Nat.Coprime (a*k) (p*k+a))
    (dec : Decomposition p x (a*t) (p*k*t)) :
    ∃ Q, Q ∣ p*k+a ∧ (4*(a*k) ∣ p+Q ∨ 4*(a*k) ∣ 1+Q) := by
  obtain ⟨hx,hy,hz,h⟩ := dec
  have ha := Nat.pos_of_mul_pos_right hy
  have ht := Nat.pos_of_mul_pos_left hy
  have hk := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hz)
  have hn : 0 < p*k+a := by omega
  have eq : 4*x*(a*k)*t = (p*k+a)*x+p*(a*k)*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos ht)
    calc
      _ = 4*x*(a*t)*(p*k*t) := by ring
      _ = _ := by rw [h]; ring
  have mx : a*k ∣ x := by
    apply cop.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (show a*k ∣ p*(a*k)*t from ⟨p*t,by ring⟩)).mpr
    rw [← eq]
    exact ⟨4*x*t,by ring⟩
  obtain ⟨C,rfl⟩ := mx
  have hC := Nat.pos_of_mul_pos_left hx
  have bal : 4*(a*k)*C*t = (p*k+a)*C+p*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hk)
    calc
      _ = 4*(a*k*C)*(a*k)*t := by ring
      _ = _ := by rw [eq]; ring
  have cpt : C ∣ p*t := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left C (p*k+a))).mpr
    rw [← bal]
    exact ⟨4*(a*k)*t, by ring⟩
  by_cases hpc : p ∣ C
  · obtain ⟨c,rfl⟩ := hpc
    have ct : c ∣ t := Nat.dvd_of_mul_dvd_mul_left hp.pos cpt
    have eq' : 4*(a*k)*c*t = (p*k+a)*c+1*t := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        _ = 4*(a*k)*(p*c)*t := by ring
        _ = _ := by rw [bal]; ring
    obtain ⟨Q,hQ,h1⟩ :=
      extractFactor hn (Nat.pos_of_mul_pos_left hC) ct eq'
    exact ⟨Q,hQ,Or.inr h1⟩
  · have ct := (hp.coprime_iff_not_dvd.mpr hpc).symm.dvd_of_dvd_mul_left cpt
    obtain ⟨Q,hQ,h1⟩ := extractFactor hn hC ct bal
    exact ⟨Q,hQ,Or.inl h1⟩

/-- Exact characterization for a fixed denominator ratio, before ordering. -/
theorem fixedRatioIff {p a k : ℕ} (hp : p.Prime)
    (cop : Nat.Coprime (a*k) (p*k+a)) :
    (∃ x t, Decomposition p x (a*t) (p*k*t)) ↔
    ∃ Q, Q ∣ p*k+a ∧ (4*(a*k) ∣ p+Q ∨ 4*(a*k) ∣ 1+Q) := by
  constructor
  · rintro ⟨x,t,h⟩
    exact factorOfFixedRatio hp cop h
  rintro ⟨Q,⟨D,hD⟩,⟨c,hc⟩ | ⟨c,hc⟩⟩
  · refine ⟨c*k*a,c*D,?_⟩
    rw [show a*(c*D) = c*D*a by ring, show p*k*(c*D) = p*c*k*D by ring]
    exact firstFromProduct hp.pos hD.symm (by rw [hc]; ring)
  · refine ⟨p*c*a*k,c*D,?_⟩
    rw [show a*(c*D) = c*a*D by ring, show p*k*(c*D) = p*c*D*k by ring]
    obtain ⟨hx,hy,hz,h⟩ := secondFromProduct (c := c) hp.pos hD.symm (by rw [hc]; ring)
    refine ⟨hy,hx,hz,?_⟩
    calc
      _ = 4*(c*a*D)*(p*c*a*k)*(p*c*D*k) := by ring
      _ = _ := by rw [h]; ring

end FixedRatio
end ErdosStraus.FixedRowThree
