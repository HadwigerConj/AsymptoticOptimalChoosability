import AsymptoticHadwiger.ExteriorOdd

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

structure ExitEdge (d : Data) (O M Z Y W : Names) (v u : ℕ) : Prop where
  odd : reaches d.G v O
  outside : v ∉ M
  fresh : v ∉ Z
  notFull : v ∉ Y
  inside : u ∈ W
  safe : u ∉ Z
  edge : d.G.Adj v u

theorem OutsidePieces.exit_edge (part : OutsidePieces d C O M D)
    (prof : ProfileRules p d y C L)
    (vld : Extremal p F U d) (cut : Boundary.NoCut p U d) (test : TestBounds p y z)
    (pt : 0 < p.θ) (pairs : PairTests p d Y E a) (m : W ∈ D)
    (o : x ∈ O) (xo : x ∈ d.O)
    (fees : CutCosts p y a cost (omitAt O M Z B (failed d p.q y B)) E)
    (ne : (W \ (Z ∪ failed d p.q y B)).Nonempty)
    (common : ∀ v ∈ Y, ∀ i, AHC.Path.contact L W i → L i v) :
    ∃ v u, ExitEdge d O M Z Y W v u ∧ v ∈ C ∧ v ∉ B ∧
      Sampled d p.q y (insert v (insert u B)) := by
  let H := W \ (Z ∪ failed d p.q y B)
  let T := omitAt O M Z B (failed d p.q y B)
  have inside (v) (m' : v ∈ Sample.fringe d H T) : v ∈ C := (part.boundary m m').1
  have found : ∃ v ∈ Sample.fringe d H T, v ∉ Y := by
    by_contra! all
    have sub : Sample.fringe d H T ⊆ Y := fun _ r => all _ r
    exact prof.no_cut vld cut test pt fees pairs (sdiff_subset.trans (part.sub _ m))
      ne (fun _ => inside _) sub
      (fun v r i => by
        rintro ⟨u,w,l⟩
        exact common v (sub r) i ⟨u,(mem_sdiff.mp w).1,l⟩)
      ⟨x,xo,part.exterior m sdiff_subset o⟩
  obtain ⟨v,r,k⟩ := found
  obtain ⟨c,t,f,b,n,e,u,l,edge⟩ := part.boundary m r
  obtain ⟨w,a⟩ := mem_sdiff.mp l
  have sv : Sampled d p.q y (insert v B) :=
    by_contra fun h => n (mem_filter.mpr ⟨(mem_filter.mp r).1,h⟩)
  have su : Sampled d p.q y (insert u B) :=
    by_contra fun h => a (mem_union_right _ (mem_filter.mpr ⟨prof.sub (part.sub _ m w),h⟩))
  exact ⟨v,u,⟨e,t,f,k,w,fun h => a (mem_union_left _ h),edge⟩,c,b,sv.pair su edge⟩

end
end AHC.State.Sample
