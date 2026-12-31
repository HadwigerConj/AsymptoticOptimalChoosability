import AsymptoticHadwiger.Distribution

namespace AHC
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {m s k : ℕ} {S : Finset V} {p : V → ℝ} {b : ℝ}

/-- Realise marginals on the leftover vertices using singleton outcomes. -/
theorem singletons (G : SimpleGraph V) (hm : 1 ≤ m) (hb : 0 ≤ b)
    (hp : ∀ v ∈ S, 0 ≤ p v ∧ p v ≤ b) : Realises G m S p (S.card * b) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨v,hv⟩ := he
      have sub := singleton_subset_iff.mpr hv
      have one := block (G := G) (S := {v}) (by simp [SimpleGraph.IsIndepSet])
        (m := m) (by simpa using hm) hb (p := p) (fun w hw => hp w (sub hw))
      have lt : S \ {v} ⊂ S := by
        rw [sdiff_singleton_eq_erase]
        exact erase_ssubset hv
      apply (one.join sub (ih _ lt (fun w hw => hp w (lt.1 hw)))).weaken
      have c : ((S \ {v}).card : ℝ) + 1 = S.card := by
        exact_mod_cast (show (S \ {v}).card + 1 = S.card by
          simpa using card_sdiff_add_card_eq_card sub)
      rw [← c]; linarith
    · rw [not_nonempty_iff_eq_empty.mp he] at *
      simp only [card_empty, Nat.cast_zero, zero_mul]
      exact block (by simp [SimpleGraph.IsIndepSet]) (by simp) le_rfl (by simp)

/-- Remove independent k-sets until the Ramsey bound no longer applies. -/
theorem ramsey_mass (hc : G.CliqueFree (s+1)) (hk : 0 < k) (hm : k ≤ m)
    (hb : 0 ≤ b) (hp : ∀ v ∈ S, 0 ≤ p v ∧ p v ≤ b) :
    Realises G m S p (((S.card : ℝ) / k + (k : ℝ)^s) * b) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : k^s ≤ S.card
    · rcases ramsey G s k hk S big with ⟨A,_,cl⟩ | ⟨A,sub,ind,ca⟩
      · exact (hc A cl).elim
      have small : S \ A ⊂ S := by
        refine ⟨sdiff_subset, fun h => ?_⟩
        obtain ⟨v,hv⟩ := card_pos.mp (ca.symm ▸ hk : 0 < A.card)
        exact (mem_sdiff.mp (h (sub hv))).2 hv
      have one := block ind (ca.le.trans hm) hb (p := p) (fun v hv => hp v (sub hv))
      apply (one.join sub (ih _ small (fun w hw => hp w (small.1 hw)))).weaken
      have eq : ((S \ A).card : ℝ) + k = S.card := by
        exact_mod_cast (show (S \ A).card + k = S.card by
          rw [← ca]; exact card_sdiff_add_card_eq_card sub)
      have kn : (k : ℝ) ≠ 0 := by positivity
      rw [← eq, add_div, div_self kn]; linarith
    · apply (singletons G (hk.trans_le hm) hb hp).weaken
      apply mul_le_mul_of_nonneg_right _ hb
      have h : (S.card : ℝ) ≤ (k : ℝ)^s := by exact_mod_cast (not_le.mp big).le
      exact h.trans (le_add_of_nonneg_left (by positivity))

end AHC
