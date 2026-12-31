import AsymptoticHadwiger.ReconnectBound
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- The two private ends of an induced path lie on the same side.
Remove the first end from that side, keeping the two connectivity facts
needed when attaching the path to the original one. -/
theorem Growth.route_sides (g : Growth G (insert b U) w hit r)
    (j : Joined G (insert b U)) (zU : z ∈ U) (out : b ∉ U)
    (mb : Marked hit (insert b U) b) (mz : Marked hit (insert b U) z) :
    ∃ X Y, X ∪ Y ⊆ U ∧ Disjoint X Y ∧ z ∈ X ∧
      G.IsIndepSet ↑(insert b X) ∧ G.IsIndepSet ↑Y ∧
      Joined G (insert b (X ∪ Y)) ∧ Joined G (insert b ((X ∪ Y).erase z)) := by
  obtain ⟨f,n,l,first,last⟩ := j.line (mem_insert_self _ _) (mem_insert_of_mem zU)
  let T := vertices f n
  have bt : b ∈ T := mem_vertices.mpr ⟨0,Nat.zero_le _,first⟩
  have zt : z ∈ T := mem_vertices.mpr ⟨n,le_rfl,last⟩
  have ne : b ≠ z := fun e => out (e.symm ▸ zU)
  have len : 0 < n := Nat.pos_of_ne_zero fun e => ne (first.symm.trans (e ▸ last : f 0 = z))
  have t : Line G T f n :=
    ⟨fun i a => mem_vertices.mpr ⟨i,a,rfl⟩,l.inj,l.adj⟩
  have gs := g.restrict l.sub
  have left := mb.mono l.sub
  have right := mz.mono l.sub
  obtain ⟨ends,_,_⟩ := t.ends rfl len gs (first.symm ▸ left) (last.symm ▸ right)
  have del := ends.right.delete l.joined
  rw [last] at del
  obtain ⟨c,col⟩ := l.colours
  have same := gs.same Subset.rfl l.joined col zt bt right left
  let E := T.filter (fun x => c x = c b)
  let Y := T.filter (fun x => c x ≠ c b)
  have ei : G.IsIndepSet ↑E := col.side (fun a => a = c b) (fun _ _ a b => a.trans b.symm)
  have yi : G.IsIndepSet ↑Y := col.side (fun a => a ≠ c b)
    (by intro x y; cases x <;> cases y <;> cases c b <;> simp)
  have eq : E.erase b ∪ Y = T.erase b := by
    ext x
    simp only [E,Y,mem_union,mem_filter,mem_erase]
    by_cases e : x = b <;> simp [e]; tauto
  refine ⟨E.erase b,Y,?_,?_,mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨zt,same⟩⟩,
    ?_,yi,?_,?_⟩
  · rw [eq]
    intro x h
    exact (mem_insert.mp (l.sub (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  · exact disjoint_left.mpr fun _ a h => (mem_filter.mp h).2 (mem_filter.mp (mem_erase.mp a).2).2
  · rwa [insert_erase (show b ∈ E from mem_filter.mpr ⟨bt,rfl⟩)]
  · rw [eq,insert_erase bt]; exact l.joined
  rw [eq,erase_right_comm,insert_erase (mem_erase.mpr ⟨ne,bt⟩)]
  exact del
end
end AHC.Path
