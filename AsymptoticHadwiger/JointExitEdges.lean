import AsymptoticHadwiger.ChooseExitEdge

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

/-- Choose both ends of every boundary edge, keeping all previous
choices fixed. The edges need not be disjoint. -/
theorem joint_exits (sample : Sampled d p.q y B)
    (step : ∀ R, B ⊆ R → R.card + 2 ≤ B.card + 2*D.card → Sampled d p.q y R →
      ∀ W ∈ D, ∃ v u, ExitEdge d O M Z Y W v u ∧ v ∈ C ∧ u ∈ C ∧
        Sampled d p.q y (insert v (insert u R))) :
    ∃ R, B ⊆ R ∧ R ⊆ B ∪ (C \ Z) ∧ R.card ≤ B.card + 2*D.card ∧ Sampled d p.q y R ∧
      ∀ W ∈ D, ∃ v ∈ R, ∃ u ∈ R, ExitEdge d O M Z Y W v u := by
  induction D using Finset.induction_on with
  | empty => exact ⟨B,Subset.rfl,subset_union_left,by simp,sample,by simp⟩
  | insert W D fresh ih =>
    have eq := card_insert_of_notMem fresh
    rw [eq] at step ⊢
    obtain ⟨R,b,s,sz,m,ok⟩ := ih (fun R l k a T t =>
      step R l (by omega) a T (mem_insert_of_mem t))
    obtain ⟨v,u,e,vc,uc,h⟩ := step R b (by omega) m W (mem_insert_self _ _)
    have sub : R ⊆ insert v (insert u R) := (subset_insert _ _).trans (subset_insert _ _)
    refine ⟨_,b.trans sub,insert_subset (mem_union_right _ (mem_sdiff.mpr ⟨vc,e.fresh⟩))
      (insert_subset (mem_union_right _ (mem_sdiff.mpr ⟨uc,e.safe⟩)) s),?_,h,?_⟩
    · have a := card_insert_le v (insert u R)
      have b := card_insert_le u R
      omega
    intro T t
    rcases mem_insert.mp t with rfl|o
    · exact ⟨_,mem_insert_self _ _,_,mem_insert_of_mem (mem_insert_self _ _),e⟩
    obtain ⟨i,l,j,n,r⟩ := ok T o
    exact ⟨_,sub l,_,sub n,r⟩

end
end AHC.State.Sample
