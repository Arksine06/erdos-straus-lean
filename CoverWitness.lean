import UniversalGlue

/-!
# Residue certificates for the Erdos-Straus project

The last lifting step of the double-negative branch raises the modulus from
629909280 to 3149546400. We prove exhaustiveness of its ten candidate lifts
for every natural number satisfying either parent congruence. This step is
independent of the separate decomposition identities associated with eight
of the ten lifts. We additionally verify positive denominators for the two
lifts to which the same Type II certificate with parameter 575 applies.

We also characterize exactly the squares of units modulo 840. All finite
calculations use the kernel's ordinary decision procedure.
-/

namespace ErdosStraus.Cover

private theorem liftFive (r k : Nat) (hr : r < 629909280) :
    (r + 629909280 * k) % 3149546400 =
      r + 629909280 * (k % 5) := by
  have hk := Nat.mod_add_div k 5
  have hsmall := Nat.mod_lt k (by decide : 0 < 5)
  have hsplit : r + 629909280 * k =
      (r + 629909280 * (k % 5)) + 3149546400 * (k / 5) := by omega
  have hbound : r + 629909280 * (k % 5) < 3149546400 := by omega
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

/-- The lift index is an explicit digit of the quotient. -/
theorem finalLiftIndex (n : Nat) :
    n % 3149546400 =
      n % 629909280 + 629909280 * ((n / 629909280) % 5) := by
  calc
    n % 3149546400 =
        (n % 629909280 + 629909280 * (n / 629909280)) % 3149546400 :=
      congrArg (fun x : Nat => x % 3149546400) (Nat.mod_add_div n 629909280).symm
    _ = _ := liftFive _ _ (Nat.mod_lt _ (by decide))

/-- All natural numbers in the two parent classes lie in these ten children. -/
theorem finalLiftRows (n : Nat)
    (parent : n % 629909280 = 209577601 ∨ n % 629909280 = 342190081) :
    let r := n % 3149546400
    r = 209577601 ∨ r = 839486881 ∨ r = 1469396161 ∨
    r = 2099305441 ∨ r = 2729214721 ∨
    r = 342190081 ∨ r = 972099361 ∨ r = 1602008641 ∨
    r = 2231917921 ∨ r = 2861827201 := by
  dsimp only
  rw [finalLiftIndex]
  have h := Nat.mod_lt (n / 629909280) (by decide : 0 < 5)
  have casesFive : (n / 629909280) % 5 = 0 ∨ (n / 629909280) % 5 = 1 ∨
      (n / 629909280) % 5 = 2 ∨ (n / 629909280) % 5 = 3 ∨
      (n / 629909280) % 5 = 4 := by omega
  rcases parent with hp | hp <;>
    rcases casesFive with hi | hi | hi | hi | hi <;> rw [hp, hi] <;> decide

/-- The Type II identity with parameters 575 and 1296 supplies denominators
throughout the progression 566 modulo 575. -/
theorem decomposition566 (n : Nat) (h : n % 575 = 566) :
    ∃ x y z, ErdosStraus.Universal.Decomposition n x y z := by
  let b := 4 + 4 * (n / 575)
  have hk := Nat.mod_add_div n 575
  rw [h] at hk
  have hn : 0 < n := by omega
  have hb : 0 < b := by dsimp [b]; omega
  have hid : 36 + b + 4 * n = 576 * b := by dsimp [b]; omega
  refine ⟨36 * b, 144 * n, 4 * n * b,
    Nat.mul_pos (by decide) hb, Nat.mul_pos (by decide) hn,
    Nat.mul_pos (Nat.mul_pos (by decide) hn) hb, ?_⟩
  calc
    4 * (36 * b) * (144 * n) * (4 * n * b)
        = (144 * n * n * b) * (576 * b) := by
      change _ = (144 * n * n * b) * ((4 * 36 * 4) * b)
      ac_rfl
    _ = (144 * n * n * b) * (36 + b + 4 * n) := by rw [hid]
    _ = n * ((36 * b) * (144 * n) + (36 * b) * (4 * n * b) +
        (144 * n) * (4 * n * b)) := by
      have hmiddle : (144 * n * n * b) * b = n * ((36 * b) * (4 * n * b)) := by
        change ((36 * 4) * n * n * b) * b = _
        ac_rfl
      simp only [Nat.mul_add]
      rw [hmiddle]
      ac_rfl

/-- Two of the ten lifted classes admit positive solutions for every input. -/
theorem twoLiftDecompositions (n : Nat)
    (h : n % 3149546400 = 2099305441 ∨ n % 3149546400 = 1602008641) :
    ∃ x y z, ErdosStraus.Universal.Decomposition n x y z := by
  apply decomposition566
  rw [← Nat.mod_mod_of_dvd n (by decide : 575 ∣ 3149546400)]
  rcases h with h | h <;> rw [h] <;> decide

/-- The six canonical representatives of unit squares modulo 840. -/
abbrev SquareRow840 (r : Nat) : Prop :=
  r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem unitSquareTable :
    ∀ t : Fin 840, Nat.gcd t.val 840 = 1 →
      SquareRow840 ((t.val * t.val) % 840) := by decide

/-- A natural number is one of the six residues exactly when it is the
canonical remainder of the square of a unit. -/
theorem unitSquares840 (r : Nat) :
    (∃ t : Nat, Nat.gcd t 840 = 1 ∧ (t * t) % 840 = r) ↔ SquareRow840 r := by
  constructor
  · rintro ⟨t, ht, hr⟩
    have hcop : Nat.gcd (t % 840) 840 = 1 := by
      calc
        Nat.gcd (t % 840) 840 = Nat.gcd 840 t := (Nat.gcd_rec 840 t).symm
        _ = Nat.gcd t 840 := Nat.gcd_comm _ _
        _ = 1 := ht
    rw [← hr, Nat.mul_mod]
    exact unitSquareTable ⟨t % 840, Nat.mod_lt _ (by decide)⟩ hcop
  · intro h
    rcases h with h | h | h | h | h | h <;> subst r
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨13, by decide, by decide⟩
    · exact ⟨17, by decide, by decide⟩
    · exact ⟨19, by decide, by decide⟩
    · exact ⟨23, by decide, by decide⟩

end ErdosStraus.Cover
