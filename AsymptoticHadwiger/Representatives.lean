import AsymptoticHadwiger.Components
namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {U S : Finset ℕ} {a : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

theorem ClosedPart.trans {T} (p : ClosedPart G U S) (q : ClosedPart G S T) :
    ClosedPart G U T :=
  ⟨q.1.trans p.1,fun i hi k hk e => q.2 i hi k (p.2 i (q.1 hi) k hk e) e⟩

/-- Select one neighbour per component. A lower bound b on the charge
of a component bounds the number of selected vertices. -/
theorem Rooted.representatives (h : Rooted G U a hit) (g : Growth G U w hit r)
    (q : ℕ → ℝ) (b : ℝ)
    (pay : ∀ S, ClosedPart G U S → S.Nonempty → b ≤ ∑ v ∈ S, q v) :
    ∃ X ⊆ U, ∃ Z ⊆ U, G.IsIndepSet ↑X ∧ G.IsIndepSet ↑Z ∧
      (∀ v ∈ X, ¬G.Adj a v) ∧ (∀ v ∈ Z, G.Adj a v) ∧
      (∑ v ∈ U, w v) ≤ 2*(∑ v ∈ X, w v) + (∑ v ∈ Z, w v) ∧
      Z.card * b ≤ ∑ v ∈ U, q v := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases j : Joined G U
    · obtain ⟨_,z,hz,e,X,x,i,av,bd⟩ := (h.induction_bound g).2 j
      exact ⟨_,x,{z},singleton_subset_iff.mpr hz,i,by simp [SimpleGraph.IsIndepSet],
        av,by simpa using e,by simpa using bd,by
          simpa using pay U ⟨Subset.rfl,fun _ _ _ hy _ => hy⟩ ⟨z,hz⟩⟩
    by_cases ne : U.Nonempty
    · obtain ⟨v,hv⟩ := ne
      obtain ⟨S,cl,js,m⟩ := component G hv
      have lt : S ⊂ U := ⟨cl.1,fun k => j (Subset.antisymm cl.1 k ▸ js)⟩
      have lt' : U \ S ⊂ U := ⟨sdiff_subset,fun k => (mem_sdiff.mp (k hv)).2 m⟩
      obtain ⟨X,x,Z,z,ix,iz,ax,az,l,c⟩ := ih _ lt (h.part cl) (g.restrict cl.1)
        (fun _ p => pay _ (cl.trans p))
      obtain ⟨A,s,B,t,ia,ib,aa,ab,k,d⟩ := ih _ lt' (h.part cl.compl) (g.restrict lt'.1)
        (fun _ p => pay _ (cl.compl.trans p))
      have dis : Disjoint S (U \ S) := disjoint_left.mpr fun _ h r => (mem_sdiff.mp r).2 h
      refine ⟨_,union_subset (x.trans cl.1) (s.trans lt'.1),
        _,union_subset (z.trans cl.1) (t.trans lt'.1),cl.ind_union x s ix ia,
        cl.ind_union z t iz ib,fun v r => (mem_union.mp r).elim (ax v) (aa v),
        fun v r => (mem_union.mp r).elim (az v) (ab v),?_,?_⟩
      · rw [sum_union (dis.mono x s),sum_union (dis.mono z t)]
        linarith [sum_sdiff cl.1 (f := w)]
      · rw [card_union_of_disjoint (dis.mono z t),Nat.cast_add,add_mul]
        linarith [sum_sdiff cl.1 (f := q)]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,Subset.rfl,∅,Subset.rfl,by simp [SimpleGraph.IsIndepSet]⟩

theorem joined_star (G : SimpleGraph ℕ) (S : Finset ℕ) (h : ∀ v ∈ S, G.Adj a v) :
    Joined G (insert a S) := by
  induction S using Finset.induction_on with
  | empty => exact .single _
  | @insert b S _ ih =>
    rw [insert_comm]
    exact .add (ih (fun v m => h _ (mem_insert_of_mem m))) (mem_insert_self _ _)
      (h b (mem_insert_self _ _))

end AHC.Path
