import AsymptoticHadwiger.Route
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- Section 6(a). A neighbour seeing a private label at a can touch
the rest of the path only at its first position. -/
theorem EndData.no_chord (l : EndData G D hit a x)
    (mn : MinimumFor G hit F D z)
    (g : Growth G (insert z D) w hit r)
    (ba : b ≠ a) (bx : b ≠ x) (bd : b ∈ D) (mb : Marked hit D b)
    (az : G.Adj a z) (pr : PrivateAt hit D a i) (seen : hit i z) :
    ∀ v ∈ (D.erase a).erase x, ¬G.Adj v z := by
  intro v m e
  obtain ⟨j,_,p,q⟩ := l.short_miss mn ⟨v,m,e⟩
  have ad := l.leaf.1
  have ma : Marked hit (insert z D) a :=
    ⟨j,p.1,fun u k t => p.2 _ ((mem_insert.mp k).resolve_left (fun h => q (h ▸ t))) t⟩
  obtain ⟨k,h,only⟩ := mb
  have ua := mem_insert_of_mem (b:=z) ad
  have miss : ¬hit k z := fun u => g.different_profiles ua (mem_insert_self _ _) p.1 q u
    (fun h => ba (only _ ad h).symm) az
  have bmark : Marked hit (insert z D) b := ⟨k,h,fun u t y =>
    only _ ((mem_insert.mp t).resolve_left (fun e => miss (e ▸ y))) y⟩
  let R := (D.erase a).erase x
  have br : b ∈ R := mem_erase.mpr ⟨bx,mem_erase.mpr ⟨ba,bd⟩⟩
  obtain ⟨f,n,path,fst,lst⟩ := (l.conn.add m e).line (mem_insert_of_mem br) (mem_insert_self _ _)
  have s : vertices f n ⊆ insert z D := path.sub.trans
    (insert_subset_insert z ((erase_subset _ _).trans (erase_subset _ _)))
  have aout : a ∉ vertices f n := by
    intro t
    exact notMem_erase _ _ (mem_erase.mp ((mem_insert.mp (path.sub t)).resolve_left az.ne)).2
  have zm : Marked hit (vertices f n) z := by
    refine ⟨i,seen,fun u t y => (mem_insert.mp (path.sub t)).resolve_right (fun b => ?_)⟩
    obtain ⟨ne,d⟩ := mem_erase.mp (mem_erase.mp b).2
    exact ne (pr.2 _ d y)
  have sub := union_subset s (singleton_subset_iff.mpr ua)
  obtain ⟨c,col⟩ := path.colours
  have m' := mem_singleton_self a
  refine (g.restrict sub).no_bridge path.joined (.single a) col
    ⟨fun _ => true,by simp [Proper]⟩ (disjoint_singleton_right.mpr aout)
    (mem_vertices.mpr ⟨n,le_rfl,lst⟩) m' az.symm ?_ zm (ma.mono (singleton_subset_iff.mpr ua))
    (mem_vertices.mpr ⟨0,Nat.zero_le _,fst⟩) m' (bmark.mono sub) (ma.mono sub)
  intro u t d h e
  obtain rfl := mem_singleton.mp h
  refine ⟨(mem_insert.mp (path.sub t)).resolve_right (fun b => ?_),rfl⟩
  exact (mem_erase.mp b).1 (l.leaf.2.2.2 _ (mem_erase.mp (mem_erase.mp b).2).2 e.symm)
end
end AHC.Path
