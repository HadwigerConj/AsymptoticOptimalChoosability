import AsymptoticHadwiger.Attachments

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {U S : Finset ℕ} {a z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

theorem PairBound.merge (cl : ClosedPart G U S) (s : PairBound G S a w)
    (t : PairBound G (U \ S) a w) : PairBound G U a w := by
  obtain ⟨X,xs,Y,ys,ix,iy,ax,l⟩ := s
  obtain ⟨A,at',B,bt,ia,ib,aa,m⟩ := t
  have dis : Disjoint S (U \ S) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  refine ⟨_,union_subset (xs.trans cl.1) (at'.trans sdiff_subset),
    _,union_subset (ys.trans cl.1) (bt.trans sdiff_subset),
    cl.ind_union xs at' ix ia,cl.ind_union ys bt iy ib,fun v hv => ?_,?_⟩
  · exact (mem_union.mp hv).elim (ax v) (aa v)
  · rw [sum_union (dis.mono xs at'),sum_union (dis.mono ys bt)]
    linarith [sum_sdiff cl.1 (f := w)]

theorem PairBound.lift (pair : PairBound G (U.erase z) z w) (hz : z ∈ U)
    (az : G.Adj a z) (unique : ∀ v ∈ U, G.Adj a v → v = z) :
    AnchorBound G U a w := by
  obtain ⟨X,xs,Y,ys,ix,iy,av,b⟩ := pair
  have avoid (T : Finset ℕ) (sub : T ⊆ U.erase z) (v) (hv : v ∈ T) : ¬G.Adj a v :=
    fun e => (mem_erase.mp (sub hv)).1 (unique v (mem_erase.mp (sub hv)).2 e)
  have ins : G.IsIndepSet ↑(insert z X) := by
    rw [coe_insert]
    apply ix.insert
    intro v hv _
    exact ⟨av v hv,fun e => av v hv e.symm⟩
  have x := xs.trans (erase_subset _ _)
  have y := ys.trans (erase_subset _ _)
  rw [sum_erase_eq_sub hz] at b
  refine ⟨⟨_,y,_,insert_subset hz x,iy,ins,avoid Y ys,?_⟩,_,hz,az,?_⟩
  · rw [sum_insert (show z ∉ X from fun m => notMem_erase _ _ (xs m))]
    linarith
  · rcases le_total (∑ v ∈ X, w v) (∑ v ∈ Y, w v) with le | le
    · exact ⟨_,y,iy,avoid Y ys,by linarith⟩
    · exact ⟨_,x,ix,avoid X xs,by linarith⟩

theorem Rooted.multiple (h : Rooted G U a hit) (growth : Growth G U w hit r) (j : Joined G U)
    {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (ax : G.Adj a x) (ay : G.Adj a y) : AnchorBound G U a w := by
  have ends (v) (hv : v ∈ U) (conn : Joined G (U.erase v)) : Marked hit U v := by
    apply h.required _ hv
    by_cases e : x = v
    · exact .add conn (mem_erase.mpr ⟨fun d => ne (e.trans d.symm),hy⟩) ay.symm
    · exact .add conn (mem_erase.mpr ⟨e,hx⟩) ax.symm
  rcases growth.path_of_noncut j ends with one|⟨f,n,l,eq,_,_,left,right⟩
  · have lt := card_lt_card (show ({x} : Finset ℕ) ⊂ U from
      ⟨singleton_subset_iff.mpr hx,fun k => ne (mem_singleton.mp (k hy)).symm⟩)
    simp [one] at lt
  · exact l.bound eq growth h left right hx hy ne ax ay

theorem Rooted.induction_bound (h : Rooted G U a hit) (growth : Growth G U w hit r) :
    PairBound G U a w ∧ (Joined G U → AnchorBound G U a w) := by
  induction U using Finset.strongInductionOn generalizing a with
  | _ U ih =>
    by_cases j : Joined G U
    · obtain ⟨v⟩ := (joined_iff.mp j).nonempty
      obtain ⟨z,hz,az⟩ := h.neighbour ⟨_,v.property⟩
      suffices result : AnchorBound G U a w from ⟨result.1,fun _ => result⟩
      by_cases unique : ∀ u ∈ U, G.Adj a u → u = z
      · exact (ih _ (erase_ssubset hz) (h.reanchor j hz az)
          (growth.restrict (erase_subset _ _))).1.lift hz az unique
      · push Not at unique
        obtain ⟨u,hu,au,ne⟩ := unique
        exact h.multiple growth j hu hz ne au az
    refine ⟨?_,fun p => (j p).elim⟩
    by_cases ne : U.Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨S,cl,js,m⟩ := component G hx
      have lt : S ⊂ U := ⟨cl.1,fun k => j (Subset.antisymm cl.1 k ▸ js)⟩
      have lt' : U \ S ⊂ U := ⟨sdiff_subset,fun k => (mem_sdiff.mp (k hx)).2 m⟩
      exact PairBound.merge cl (ih _ lt (h.part cl) (growth.restrict cl.1)).1
        (ih _ lt' (h.part cl.compl) (growth.restrict sdiff_subset)).1
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,Subset.rfl,∅,Subset.rfl,by simp [SimpleGraph.IsIndepSet]⟩

end AHC.Path
