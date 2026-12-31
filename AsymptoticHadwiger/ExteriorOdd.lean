import AsymptoticHadwiger.Ordering
import AsymptoticHadwiger.PieceCosts

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

/-- The omissions for the cut can include the fixed sample. The
odd positions are always retained on the exterior. -/
def omitAt (O M Z B R : Names) := (M ∪ Z ∪ B ∪ R) \ O

theorem OutsidePieces.exterior (part : OutsidePieces d C O M D)
    (m : W ∈ D) (sub : H ⊆ W) (o : x ∈ O) :
    x ∉ H ∧ x ∉ Sample.fringe d H (omitAt O M Z B N) ∧ x ∉ omitAt O M Z B N := by
  refine ⟨fun e => part.off _ m _ (sub e) (.inl o),?_,fun e => (mem_sdiff.mp e).2 o⟩
  intro r
  obtain ⟨_,_,_,v,l,e⟩ := mem_filter.mp r
  exact part.off _ m v (sub l) (.inr ⟨x,o,e.symm⟩)

theorem OutsidePieces.boundary (part : OutsidePieces d C O M D)
    (m : W ∈ D)
    (e : x ∈ Sample.fringe d (W \ (Z ∪ N)) (omitAt O M Z B N)) :
    x ∈ C ∧ x ∉ M ∧ x ∉ Z ∧ x ∉ B ∧ x ∉ N ∧
    reaches d.G x O ∧ reaches d.G x (W \ (Z ∪ N)) := by
  obtain ⟨o,out,keep,v,s,edge⟩ := mem_filter.mp e
  have vw := (mem_sdiff.mp s).1
  have off : x ∉ O := fun r => part.off _ m _ vw (.inr ⟨_,r,edge.symm⟩)
  have no : x ∉ M ∪ Z ∪ B ∪ N := fun h => keep (mem_sdiff.mpr ⟨h,off⟩)
  simp only [mem_union,not_or] at no
  obtain ⟨c,r⟩ := part.cover _ o no.1.1.1
  refine ⟨c,no.1.1.1,no.1.1.2,no.1.2,no.2,?_,v,s,edge.symm⟩
  rcases r with h|⟨T,t,l⟩
  · obtain ⟨u,a,f⟩ := h.resolve_left off
    exact ⟨u,a,f.symm⟩
  by_cases eq : W = T
  · subst T
    exact (out (mem_sdiff.mpr ⟨l,fun k => (mem_union.mp k).elim no.1.1.2 no.2⟩)).elim
  exact ((part.apart _ m _ t eq v vw x l).2 edge).elim

end
end AHC.State.Sample
