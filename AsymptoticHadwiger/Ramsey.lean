import AsymptoticHadwiger.Basic

/-! A polynomial Ramsey bound by neighbourhood induction, following the
Erdős–Szekeres recurrence. We only need a power bound, not the binomial coefficient. -/

namespace AHC
open Finset
variable {V : Type} {G : SimpleGraph V}

/-- Either a clique of size s+1 or an independent set of size k. -/
theorem ramsey (G : SimpleGraph V) (s k : ℕ) (hk : 0 < k) (S : Finset V)
    (hS : k ^ s ≤ S.card) :
    (∃ A ⊆ S, G.IsNClique (s+1) A) ∨
    ∃ A ⊆ S, G.IsIndepSet ↑A ∧ A.card = k := by
  classical
  induction s generalizing S with
  | zero =>
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by simpa using hS)
    exact Or.inl ⟨{v}, singleton_subset_iff.mpr hv, by simp [SimpleGraph.isNClique_iff]⟩
  | succ s ih =>
    by_cases hc : ∃ A ⊆ S, G.IsNClique (s+2) A
    · exact Or.inl hc
    right
    by_contra no
    have aux (m : ℕ) (T : Finset V) (sub : T ⊆ S) (size : m * k^s ≤ T.card) :
        ∃ A ⊆ T, G.IsIndepSet ↑A ∧ A.card = m := by
      induction m generalizing T with
      | zero => exact ⟨∅, empty_subset _, by simp [SimpleGraph.IsIndepSet]⟩
      | succ m rec =>
        obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card from lt_of_lt_of_le (by positivity) size)
        let N := T.filter (G.Adj v)
        have ns : N ⊆ T := filter_subset _ _
        have small : N.card < k^s := by
          by_contra! big
          rcases ih N big with ⟨A,ha,cl⟩ | ⟨A,ha,ind,ca⟩
          · exact hc ⟨insert v A, insert_subset (sub hv) (ha.trans (ns.trans sub)),
              cl.insert fun x hx => (mem_filter.mp (ha hx)).2⟩
          · exact no ⟨A,ha.trans (ns.trans sub),ind,ca⟩
        let U := T \ insert v N
        have us : U ⊆ T := sdiff_subset
        have bd : m * k^s ≤ U.card := by
          have e := card_sdiff_add_card_eq_card (insert_subset hv ns)
          have f := card_insert_le v N
          rw [Nat.succ_mul] at size
          unfold U
          omega
        obtain ⟨A,ha,ind,ca⟩ := rec U (us.trans sub) bd
        have outside (x) (hx : x ∈ A) : x ∉ insert v N := (mem_sdiff.mp (ha hx)).2
        refine ⟨insert v A, insert_subset hv (ha.trans us), ?_, ?_⟩
        · rw [coe_insert]
          apply ind.insert
          intro x hx _
          have na : ¬ G.Adj v x := fun a => outside x hx (mem_insert_of_mem (mem_filter.mpr ⟨us (ha hx), a⟩))
          exact ⟨na, fun a => na a.symm⟩
        · rw [card_insert_of_notMem (fun h => outside v h (mem_insert_self _ _)), ca]
    rw [pow_succ'] at hS
    exact no (aux k S (Subset.rfl) hS)

end AHC
