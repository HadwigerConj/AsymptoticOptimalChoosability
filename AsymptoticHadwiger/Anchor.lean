import AsymptoticHadwiger.Minimal

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {S T U : Finset ℕ} {a x y : ℕ}
  {hit : ι → ℕ → Prop}

theorem Joined.common (s : Joined G S) (t : Joined G T) (xs : x ∈ S) (xt : x ∈ T) :
    Joined G (S ∪ T) := by
  rcases (singleton_subset_iff.mpr xs).ssubset_or_eq with lt|eq
  · obtain ⟨u,hu,v,hv,_,e⟩ := s.edge_out lt (.single x)
    obtain rfl := mem_singleton.mp hu
    exact s.union_edge t hv xt e.symm
  · rwa [← eq,union_eq_right.mpr (singleton_subset_iff.mpr xt)]

/-- Closed under all edges inside U. -/
def ClosedPart (G : SimpleGraph ℕ) (U S : Finset ℕ) : Prop :=
  S ⊆ U ∧ ∀ x ∈ S, ∀ y ∈ U, G.Adj x y → y ∈ S

theorem ClosedPart.ind_union (p : ClosedPart G U S) {X Y : Finset ℕ}
    (xs : X ⊆ S) (yt : Y ⊆ U \ S) (ix : G.IsIndepSet ↑X) (iy : G.IsIndepSet ↑Y) :
    G.IsIndepSet ↑(X ∪ Y) := by
  have cross (u v) (hu : u ∈ X) (hv : v ∈ Y) (e : G.Adj u v) :=
    (mem_sdiff.mp (yt hv)).2 (p.2 u (xs hu) v (mem_sdiff.mp (yt hv)).1 e)
  intro u hu v hv ne e
  rcases mem_union.mp hu with i|i <;> rcases mem_union.mp hv with k|k
  · exact ix i k ne e
  · exact cross _ _ i k e
  · exact cross _ _ k i e.symm
  · exact iy i k ne e

theorem ClosedPart.compl (cl : ClosedPart G U S) : ClosedPart G U (U \ S) := by
  refine ⟨sdiff_subset,fun x hx y hy e => mem_sdiff.mpr ⟨hy,fun m => ?_⟩⟩
  exact (mem_sdiff.mp hx).2 (cl.2 _ m _ (mem_sdiff.mp hx).1 e.symm)

theorem component (G : SimpleGraph ℕ) (hx : x ∈ U) :
    ∃ S, ClosedPart G U S ∧ Joined G S ∧ x ∈ S := by
  classical
  let C := U.powerset.filter fun S => Joined G S ∧ x ∈ S
  have mem (S) : S ∈ C ↔ S ⊆ U ∧ Joined G S ∧ x ∈ S := by simp [C]
  obtain ⟨S,m,maxS⟩ := exists_max_image C Finset.card
    ⟨{x},(mem _).mpr ⟨singleton_subset_iff.mpr hx,.single x,by simp⟩⟩
  obtain ⟨sub,j,h⟩ := (mem _).mp m
  refine ⟨S,⟨sub,?_⟩,j,h⟩
  intro i hi y hy e
  by_contra ny
  have k := maxS _ ((mem _).mpr ⟨insert_subset hy sub,.add j hi e,mem_insert_of_mem h⟩)
  rw [card_insert_of_notMem ny] at k
  omega

theorem ClosedPart.anchored (cl : ClosedPart G U S)
    (j : Joined G (insert a U)) : Joined G (insert a S) := by
  obtain ⟨T,ct,jt,at'⟩ := component G (mem_insert_self a S)
  have all (y) (hy : y ∈ insert a U) : y ∈ S → y ∈ T := by
    apply j.spread (P := fun v => v ∈ S → v ∈ T) (mem_insert_self a U) (fun _ => at') _ hy
    intro i hi v _ e ih hv
    apply ct.2 i _ v (mem_insert_of_mem hv) e
    rcases mem_insert.mp hi with rfl|m
    · exact at'
    · exact ih (cl.2 v hv i m e.symm)
  have eq : T = insert a S := by
    apply Subset.antisymm ct.1
    intro i hi
    rcases mem_insert.mp hi with rfl | m
    · exact at'
    · exact all _ (mem_insert_of_mem (cl.1 m)) m
  exact eq ▸ jt

/-- Every ordinary vertex removable while preserving connectivity with the
anchor has a private label. Minimality is used only through this fact. -/
structure Rooted (G : SimpleGraph ℕ) (U : Finset ℕ) (a : ℕ) (hit : ι → ℕ → Prop) : Prop where
  outside : a ∉ U
  conn : Joined G (insert a U)
  required : ∀ v ∈ U, Joined G (insert a (U.erase v)) → Marked hit U v

theorem Rooted.part (h : Rooted G U a hit) (cl : ClosedPart G U S) : Rooted G S a hit := by
  refine ⟨fun m => h.outside (cl.1 m),cl.anchored h.conn,?_⟩
  intro v hv j
  have j' := j.common (cl.compl.anchored h.conn) (mem_insert_self _ _) (mem_insert_self _ _)
  have eq : insert a (S.erase v) ∪ insert a (U \ S) = insert a (U.erase v) := by
    ext i
    have := @cl.1 i
    simp only [mem_union,mem_insert,mem_sdiff,mem_erase]
    grind
  exact (h.required _ (cl.1 hv) (eq ▸ j')).mono cl.1

theorem Rooted.neighbour (h : Rooted G U a hit) (ne : U.Nonempty) :
    ∃ z ∈ U, G.Adj a z := by
  obtain ⟨u,hu⟩ := ne
  have lt : {a} ⊂ insert a U := by
    refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),fun k => ?_⟩
    exact h.outside (mem_singleton.mp (k (mem_insert_of_mem hu)) ▸ hu)
  obtain ⟨i,m,y,hy,ny,e⟩ := h.conn.edge_out lt (.single a)
  obtain rfl := mem_singleton.mp m
  exact ⟨y,(mem_insert.mp hy).resolve_left (fun t => ny (mem_singleton.mpr t)),e⟩

theorem Rooted.reanchor (h : Rooted G U a hit) (j : Joined G U) (hx : x ∈ U)
    (adj : G.Adj a x) : Rooted G (U.erase x) x hit := by
  refine ⟨notMem_erase _ _,by rwa [insert_erase hx],?_⟩
  intro v hv k
  have m : x ∈ U.erase v := mem_erase.mpr ⟨(mem_erase.mp hv).1.symm,hx⟩
  rw [erase_right_comm,insert_erase m] at k
  exact (h.required _ (mem_erase.mp hv).2 (.add k m adj.symm)).mono (erase_subset _ _)

end AHC.Path
