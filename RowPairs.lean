import Mathlib.Data.Finset.Card

/-!
# Disjoint pairs on repeated rows

The finite extraction in Section 7 of *Many small first denominators for
the Erdős–Straus equation*. The finite set consists of the successful q
across all ranges, with one row per q. A row can supply several pairs.
-/

namespace ErdosStraus.RowPairs

variable {Q H : Type*}

/-- Read each ordered pair from left to right, preserving the order of the pairs. -/
def entries (L : List (Q × Q)) : List Q := L.flatMap fun e => [e.1,e.2]

/-- If N hits use R distinct rows and N − R ≥ 2s, select an ordered list of
s same-row pairs. All 2s entries are distinct hits from the original set. -/
theorem extract [DecidableEq H] (A : Finset Q) (row : Q → H) {s : ℕ}
    (hexcess : 2*s ≤ A.card - (A.image row).card) :
    ∃ L : List (Q × Q), L.length = s ∧
      (∀ e ∈ L, row e.1 = row e.2) ∧
      (entries L).length = 2*s ∧ (entries L).Nodup ∧
      ∀ q ∈ entries L, q ∈ A := by
  classical
  induction s generalizing A with
  | zero => exact ⟨[],rfl,by simp,rfl,List.nodup_nil,by simp [entries]⟩
  | succ s ih =>
    obtain ⟨a,ha,b,hb,hab,heq⟩ :=
      Finset.exists_ne_map_eq_of_card_image_lt (s := A) (f := row) (by omega)
    -- Removing the two selected hits reduces the excess by at most two.
    let B := (A.erase a).erase b
    have hsub : B ⊆ A := (Finset.erase_subset b _).trans (Finset.erase_subset a _)
    have hcard : B.card + 2 = A.card := by
      have hb' : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
      exact (congrArg Nat.succ (Finset.card_erase_add_one hb')).trans
        (Finset.card_erase_add_one ha)
    have hrows := Finset.card_le_card (Finset.image_mono row hsub)
    obtain ⟨L,hl,hr,hn,hd,hm⟩ := ih B (by omega)
    have fresh : ∀ q ∈ entries L, q ≠ a ∧ q ≠ b := by
      intro q hq
      obtain ⟨hqb,hq'⟩ := Finset.mem_erase.mp (hm q hq)
      exact ⟨(Finset.mem_erase.mp hq').1,hqb⟩
    refine ⟨(a,b) :: L,by rw [List.length_cons,hl],?_,?_,?_,?_⟩
    · intro e h
      rcases List.mem_cons.mp h with rfl|h'
      · exact heq
      · exact hr _ h'
    · change (a :: b :: entries L).length = _
      rw [List.length_cons,List.length_cons,hn]
      omega
    · change (a :: b :: entries L).Nodup
      rw [List.nodup_cons,List.nodup_cons]
      refine ⟨?_,fun h => (fresh b h).2 rfl,hd⟩
      intro h
      exact (List.mem_cons.mp h).elim hab (fun h' => (fresh a h').1 rfl)
    · intro q h
      change q ∈ a :: b :: entries L at h
      simp only [List.mem_cons] at h
      rcases h with rfl|rfl|h'
      · exact ha
      · exact hb
      · exact hsub (hm q h')

end ErdosStraus.RowPairs
