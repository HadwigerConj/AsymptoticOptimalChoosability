import AsymptoticHadwiger.PairIndependent
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable (a : PathPair p d y L P T W S f g n m x)
include a

theorem negative {U I : Names} (sub : U ⊆ S) (j : Joined d.G U)
    (ht : AHC.Path.contact L U i) (s : I ⊆ U) (ind : d.G.IsIndepSet ↑I)
    (miss : ∀ v ∈ I, ¬L i v) :
    excess p d U I < 0 := by
  have h := a.growth.grow U sub j i ht I s ind miss
  rw [show 1 + (p.L-1) = p.L by ring] at h
  exact sub_neg.mpr h

theorem leftBound :
    excess p d (S.erase x) ((evenBoth f g n m).erase (f 0)) < 0 := by
  obtain ⟨h,t,u⟩ := a.left
  refine a.negative (erase_subset _ _) a.del ⟨_,a.first a.at0,t.1⟩
    ((erase_subset _ _).trans a.first)
    (a.ind0.mono (show ↑((evenBoth f g n m).erase (f 0)) ⊆ (↑(evenBoth f g n m) : Set ℕ)
      from erase_subset _ _)) ?_
  intro v k l
  obtain ⟨ne,p⟩ := mem_erase.mp k
  exact (mem_union.mp (a.even0 p)).elim (fun s => ne (t.2 v (a.ep s) l)) (fun s => u _ s l)

theorem rightBound :
    excess p d (insert x P) (insert x ((parity f n 0).erase (f n))) < 0 := by
  obtain ⟨i,h,t⟩ := a.miss
  refine a.negative (insert_subset a.xs a.ps) (a.ends.joined.add a.bp a.edge)
    ⟨_,mem_insert_of_mem a.bp,h.1⟩ (insert_subset_insert _ ((erase_subset _ _).trans a.ep))
    a.before ?_
  intro v m l
  have k := (mem_insert.mp m).resolve_left fun e => t (e ▸ l)
  exact (mem_erase.mp k).1 (h.2 _ (a.ep (mem_erase.mp k).2) l)

theorem oddBound :
    excess p d (P.erase (f 0) ∪ W.erase (g m)) (oddBoth f g n m) < 0 := by
  obtain ⟨i,h,t⟩ := a.hit
  refine a.negative (union_subset ((erase_subset _ _).trans a.ps) ((erase_subset _ _).trans a.ws))
    a.joinedOdd ⟨_,mem_union_left _ (mem_erase.mpr ⟨a.ab.symm,a.bp⟩),h.1⟩
    a.otherOdds a.ind2 ?_
  intro v k l
  rcases mem_union.mp (a.odd2 k) with r|r
  · obtain ⟨ne,b⟩ := mem_erase.mp (a.path.odd_inside.1 r)
    exact ne (h.2 _ b l)
  exact t _ r l

theorem cover (pos : 0 < excess p d (S.erase (g m)) (evenOdd f g n m x))
    (priv : PrivateAt L P (f n) i) : L i x ∨ ∃ v ∈ parity g m 1, L i v := by
  by_contra! h
  refine pos.not_ge (a.negative (erase_subset _ _) a.drop
    ⟨_,mem_erase.mpr ⟨a.ub.symm,a.ps a.bp⟩,priv.1⟩ a.second a.ind1 ?_).le
  intro v k l
  rcases mem_union.mp ((mem_insert.mp k).resolve_left (fun e => h.1 (e ▸ l))) with r|r
  · exact (mem_erase.mp r).1 (priv.2 _ (a.ep (mem_erase.mp r).2) l)
  exact h.2 _ r l

end PathPair
end
end AHC.State.Sample
