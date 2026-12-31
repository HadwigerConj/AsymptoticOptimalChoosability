import AsymptoticHadwiger.ReplicaPath
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

open PathPair
namespace Replica
variable {σ : ℕ → ℕ} (r : Replica p d L S σ)
include r
variable (a : PathPair p d y L P T W S f g n m x)
include a

theorem pair (rules : ProfileRules p d y C L) (into : S.image σ ⊆ C)
    (sample : Sampled d p.q y (S.image σ))
    (gr : Growth d.G (S.image σ) (rounded p d) L (p.L-1)) :
    PathPair p d y L (P.image σ) (T.image σ) (W.image σ) (S.image σ)
      (σ ∘ f) (σ ∘ g) n m (σ x) := by
  have b := a.ps a.bp
  have xp : insert x P ⊆ S := insert_subset a.xs a.ps
  refine ⟨r.first a.path a.ps rules into sample gr,r.line a.ts a.line,vertices_eq a.eq,
    a.len,congrArg σ a.start,?_,?_,?_,?_,(r.adj _ b _ a.xs).mpr a.edge,?_,?_,?_,?_,?_,
    r.marked a.ts a.ut a.right,gr⟩
  · rw [Function.comp_apply,r.erase a.ts b,← a.beyond]
  · rw [a.all,image_union,image_insert]
  · rw [← image_insert]
    exact r.disjoint xp a.ws a.dis
  · intro m
    obtain ⟨t,u,v⟩ := mem_image.mp m
    exact a.out (r.inj (a.ps u) a.xs v ▸ u)
  · rw [Function.comp_apply,parity_eq,r.erase (a.ep.trans a.ps) b]
    intro t m e
    obtain ⟨v,k,rfl⟩ := mem_image.mp m
    exact a.avoid _ k ((r.adj _ (a.ps (a.ep (mem_erase.mp k).2)) _ a.xs).mp e)
  · rw [Function.comp_apply,r.erase a.ps b,← image_insert]
    exact r.off (insert_subset a.xs ((erase_subset _ _).trans a.ps)) a.ws a.off
  · obtain ⟨i,h,j⟩ := a.hit
    exact ⟨i,(r.priv a.ps b).mpr h,r.away a.ws j⟩
  · obtain ⟨i,h,j⟩ := a.miss
    exact ⟨i,(r.priv a.ps b).mpr h,fun l => j ((r.label _ a.xs _).mp l)⟩
  obtain ⟨i,h,j⟩ := a.left
  exact ⟨i,(r.priv a.ps (a.ps a.ap)).mpr h,r.away a.ws j⟩

end Replica
end
end AHC.State.Sample
