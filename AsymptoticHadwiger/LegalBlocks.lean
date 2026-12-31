import AsymptoticHadwiger.Alteration

namespace AHC
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {E : Multiset (Finset V)} {s k : ℕ} {S T : Finset V} {b d p : ℝ}

/-- Unit coverage of a subset, measured against the full exclusion multiset. -/
def UnitMass (G : SimpleGraph V) (E : Multiset (Finset V)) (S : Finset V) (b : ℝ) : Prop :=
  ∃ μ : Finset V → ℝ, (∀ I, 0 ≤ μ I) ∧ (∀ I, μ I ≠ 0 → Legal G E I) ∧
    (∑ I, μ I) ≤ b ∧ ∀ v ∈ S, 1 ≤ marginal μ v

theorem UnitMass.weaken (h : UnitMass G E S b) (le : b ≤ d) : UnitMass G E S d := by
  obtain ⟨μ,a,c,e,m⟩ := h
  exact ⟨μ,a,c,e.trans le,m⟩

theorem UnitMass.join (_u : T ⊆ S) (a : UnitMass G E T b)
    (z : UnitMass G E (S \ T) d) : UnitMass G E S (b+d) := by
  obtain ⟨μ,h,c,e,m⟩ := a
  obtain ⟨ν,j,k,f,n⟩ := z
  refine ⟨μ+ν,fun I => add_nonneg (h I) (j I),fun I hi => ?_,?_,fun v hv => ?_⟩
  · by_cases eq : μ I = 0
    · exact k I (by simpa [eq] using hi)
    · exact c I eq
  · simp only [Pi.add_apply,sum_add_distrib]
    exact add_le_add e f
  · rw [marginal_add]
    by_cases ht : v ∈ T
    · exact (m v ht).trans (le_add_of_nonneg_right (sum_nonneg fun I _ =>
        by split; exact j I; exact le_rfl))
    · exact (n v (mem_sdiff.mpr ⟨hv,ht⟩)).trans (le_add_of_nonneg_left
        (sum_nonneg fun I _ => by split; exact h I; exact le_rfl))

theorem Legal.unit (h : Legal G E S) : UnitMass G E S 1 := by
  refine ⟨atom S 1,fun I => by simp [atom]; split <;> norm_num,fun I ne => ?_,
    atom_total.le, fun v hv => by simp [hv]⟩
  have e : I = S := by_contra fun e => ne (by simp [atom,e])
  exact e.symm ▸ h

theorem unit_singletons (G : SimpleGraph V) (S : Finset V)
    (sizes : ∀ J ∈ E, 2 ≤ J.card) : UnitMass G E S S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp,by simp,by simp⟩
  | @insert v S hv ih =>
    have ok : Legal G E {v} := by
      refine ⟨by simp [SimpleGraph.IsIndepSet],fun J hj sub => ?_⟩
      have := (sizes J hj).trans (card_le_card sub)
      simp at this
    have sub : {v} ⊆ insert v S := singleton_subset_iff.mpr (mem_insert_self _ _)
    have rem : insert v S \ {v} = S := by rw [sdiff_singleton_eq_erase,erase_insert hv]
    rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,add_comm]
    apply ok.unit.join sub
    rwa [rem]

/-- Forbid the clique only on the set being covered. -/
def NoClique (G : SimpleGraph V) (S : Finset V) (q : ℕ) :=
  ∀ I ⊆ S, ¬ G.IsNClique q I

theorem legal_blocks (hc : NoClique G S (s+1)) (hk : 0 < k)
    (sizes : ∀ J ∈ E, 2 ≤ J.card) (hp : 0 ≤ p) (le : p ≤ 1)
    (budget : (k : ℝ)^s ≤ p*b - (E.map fun J => p ^ J.card).sum) :
    UnitMass G E S ((S.card : ℝ) / k + b) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : b ≤ (S.card : ℝ)
    · obtain ⟨U,sub,good,large⟩ := alteration S (E := E)
        (fun J hj => card_pos.mp (by have := sizes J hj; omega)) hp le
      have enough : k ^ s ≤ U.card := by
        have h := budget.trans ((sub_le_sub (mul_le_mul_of_nonneg_left big hp) le_rfl).trans large)
        exact_mod_cast h
      rcases ramsey G s k hk U enough with ⟨I,hi,cl⟩ | ⟨I,hi,ind,ci⟩
      · exact (hc I (hi.trans sub) cl).elim
      have ok : Legal G E I := ⟨ind,fun J hj h => good J hj (h.trans hi)⟩
      have lt : S \ I ⊂ S := by
        refine ⟨sdiff_subset,fun h => ?_⟩
        obtain ⟨v,hv⟩ := card_pos.mp (ci.symm ▸ hk : 0 < I.card)
        exact (mem_sdiff.mp (h (sub (hi hv)))).2 hv
      apply (ok.unit.join (hi.trans sub)
        (ih _ lt fun J hj => hc J (hj.trans lt.1))).weaken
      have eq : ((S \ I).card : ℝ) + k = S.card := by
        exact_mod_cast (show (S \ I).card + k = S.card by
          rw [← ci]; exact card_sdiff_add_card_eq_card (hi.trans sub))
      rw [← eq,add_div,div_self (by positivity : (k : ℝ) ≠ 0)]
      linarith
    · exact (unit_singletons G S sizes).weaken
        ((not_le.mp big).le.trans (le_add_of_nonneg_left (by positivity)))

end AHC
