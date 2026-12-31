import AsymptoticHadwiger.SampleLeg

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

namespace Leg

theorem common (g : Growth G U w L r) (a : Leg G L h i z S P x)
    (d : Leg G L h j z T Q y) (s : P ⊆ U) (t : Q ⊆ U)
    (m : ¬contact L T i) (n : ¬contact L S j) (u : ¬L i z) (v : ¬L j z) :
    False := by
  have first : Marked L (P ∪ Q) z := by
    refine ⟨h,a.start,fun l w o => ?_⟩
    exact (mem_union.mp w).elim (fun k => a.only l k o) (fun k => d.only l k o)
  have right := d.extend n v a.sub
  rw [union_comm] at right
  exact (g.restrict (union_subset s t)).no_three (a.joined_at d.joined d.first)
    (mem_union_left _ a.last) (mem_union_right _ d.last) (mem_union_left _ a.first)
    (a.extend m u d.sub) right first
    (fun e => m ⟨y,d.final_mem,e ▸ a.label⟩) a.ends d.ends

theorem different (g : Growth G U w L r) (a : Leg G L h i z S P x)
    (d : Leg G L h j b T Q y) (s : P ⊆ U) (t : Q ⊆ U)
    (m : ¬contact L T i) (n : ¬contact L S j) (u : ¬L i b) (v : ¬L j z)
    (e : G.Adj z b) (hs : ¬contact L S h) (ht : ¬contact L T h)
    (dis : Disjoint S T) (anti : ∀ l ∈ S, ¬reaches G l T)
    (zt : ¬reaches G z T) (bs : ¬reaches G b S) : False := by
  obtain ⟨c,pc⟩ := a.two
  obtain ⟨f,pf⟩ := d.two
  have alt : ∃ k, Proper G Q k ∧ c z ≠ k b := by
    by_cases eq : c z = f b
    · exact ⟨_,pf.flip,by simp [eq]⟩
    exact ⟨_,pf,eq⟩
  obtain ⟨k,pk,ne⟩ := alt
  have sep : Disjoint P Q := by
    apply disjoint_left.mpr
    intro l lp lq
    rcases mem_insert.mp (a.sub lp) with rfl|ls
    · rcases mem_insert.mp (d.sub lq) with f|lt
      · exact e.ne f
      exact ht ⟨_,lt,a.start⟩
    rcases mem_insert.mp (d.sub lq) with rfl|lt
    · exact hs ⟨_,ls,d.start⟩
    exact disjoint_left.mp dis ls lt
  have both := merge_colours pc pk sep (by
    intro l lp o oq edge
    rcases mem_insert.mp (a.sub lp) with rfl|ls <;>
      rcases mem_insert.mp (d.sub oq) with rfl|ot
    · exact ne
    · exact (zt ⟨_,ot,edge⟩).elim
    · exact (bs ⟨_,ls,edge.symm⟩).elim
    exact (anti _ ls ⟨_,ot,edge⟩).elim)
  have left := (g.restrict s).same Subset.rfl a.joined
    (both.mono subset_union_left) a.first a.last a.marked a.finish
  have right := (g.restrict t).same Subset.rfl d.joined
    (both.mono subset_union_right) d.first d.last d.marked d.finish
  have last := d.extend n v a.sub
  rw [union_comm] at last
  have same := (g.restrict (union_subset s t)).same Subset.rfl
    (a.joined.union_edge d.joined a.first d.first e) both
    (mem_union_left _ a.last) (mem_union_right _ d.last) (a.extend m u d.sub) last
  exact both (mem_union_left _ a.first) (mem_union_right _ d.first) e
    (left.trans (same.trans right.symm))

end Leg
end
end AHC.Path
