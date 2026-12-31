import AsymptoticHadwiger.Private

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {S T U L P : Finset ℕ} {x y z a b : ℕ}
  {c d : ℕ → Bool} {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

def paint (L : Finset ℕ) (d c : ℕ → Bool) (v : ℕ) := if v ∈ L then d v else c v

theorem merge_colours (l : Proper G L d) (p : Proper G S c) (dis : Disjoint L S)
    (cross : ∀ u ∈ L, ∀ v ∈ S, G.Adj u v → d u ≠ c v) :
    Proper G (L ∪ S) (paint L d c) := by
  have left (u) (hu : u ∈ L) : paint L d c u = d u := if_pos hu
  have right (v) (hv : v ∈ S) : paint L d c v = c v :=
    if_neg (fun m => disjoint_left.mp dis m hv)
  intro u hu v hv e
  rcases mem_union.mp hu with i|i <;> rcases mem_union.mp hv with k|k
  · rw [left _ i,left _ k]; exact l i k e
  · rw [left _ i,right _ k]; exact cross _ i _ k e
  · rw [right _ i,left _ k]; exact (cross _ k _ i e.symm).symm
  · rw [right _ i,right _ k]; exact p i k e

/-- Stop at the first vertex with a neighbour in P. Earlier vertices are
outside P and have no neighbour there. -/
theorem approach (j : Joined G U) (hz : z ∈ U) (nz : z ∉ P) (pu : P ⊆ U)
    (ne : P.Nonempty) :
    ∃ L ⊆ U, Joined G L ∧ z ∈ L ∧ Disjoint L P ∧ (∃ d, Proper G L d) ∧
      ∃ x ∈ L, (∃ v ∈ P, G.Adj x v) ∧ ∀ u ∈ L, ∀ v ∈ P, G.Adj u v → u = x := by
  let Q (u : ℕ) := u ∈ P ∨ ∃ v ∈ P, G.Adj u v
  obtain ⟨v,m⟩ := ne
  obtain ⟨L,lu,jl,zl,cl,x,xl,q,only⟩ :=
    j.first hz (P := Q) ⟨v,pu m,.inl m⟩
  have out : ∀ u ∈ L, u ∉ P := by
    intro u hu
    apply jl.spread (P := fun i => i ∉ P) zl nz _ hu
    intro i hi k hk e _ kP
    exact e.ne ((only i hi (.inr ⟨k,kP,e⟩)).trans (only k hk (.inl kP)).symm)
  exact ⟨L,lu,jl,zl,disjoint_left.mpr (fun {i} h => out i h),cl,x,xl,
    q.resolve_left (out x xl),fun u hu v hv e => only u hu (.inr ⟨v,hv,e⟩)⟩

namespace Growth
variable (h : Growth G U w hit r)
include h

/-- A path from a private vertex up to its first contact with L has only
one edge to L. The colour on the far end of that edge is forced by growth. -/
private theorem arm (pu : P ⊆ U) (jp : Joined G P) (cp : Proper G P c)
    (lu : L ⊆ U) (jl : Joined G L) (cl : Proper G L d) (dis : Disjoint L P)
    (xl : x ∈ L) (contact : ∃ v ∈ P, G.Adj x v)
    (only : ∀ u ∈ L, ∀ v ∈ P, G.Adj u v → u = x)
    (zl : z ∈ L) (mz : Marked hit U z) (ap : a ∈ P) (ma : Marked hit U a)
    (eq : d z = c a) :
    ∃ S ⊆ P, a ∈ S ∧ Joined G (L ∪ S) ∧
      ∀ u ∈ L, ∀ v ∈ S, G.Adj u v → d u ≠ c v := by
  obtain ⟨S,sp,js,as',_,y,ys,e,unique⟩ := jp.first ap contact
  have J := jl.union_edge js xl ys e
  refine ⟨S,sp,as',J,?_⟩
  have ends (u) (hu : u ∈ L) (v) (hv : v ∈ S) (f : G.Adj u v) : u = x ∧ v = y := by
    have t := only u hu v (sp hv) f
    exact ⟨t,unique v hv (t ▸ f)⟩
  intro u hu v hv f
  obtain ⟨rfl,rfl⟩ := ends u hu v hv f
  intro equal
  have opposite := merge_colours cl.flip (cp.mono sp) (dis.mono_right sp) (by
    intro i hi k hk edge
    obtain ⟨ei,ek⟩ := ends i hi k hk edge
    simp [ei,ek,equal])
  have bad := h.same (union_subset lu (sp.trans pu)) J opposite
    (mem_union_left _ zl) (mem_union_right _ as') mz ma
  have na : a ∉ L := fun m => disjoint_left.mp dis m ap
  simp [paint,zl,na,eq] at bad

/-- Three private vertices in a connected set lie in a connected induced
bipartite subgraph. Only two initial segments of the first path are needed. -/
theorem bipartite_triple (j : Joined G U) (ha : a ∈ U) (hb : b ∈ U) (hz : z ∈ U)
    (ma : Marked hit U a) (mb : Marked hit U b) (mz : Marked hit U z) :
    ∃ T ⊆ U, Joined G T ∧ a ∈ T ∧ b ∈ T ∧ z ∈ T ∧ ∃ c, Proper G T c := by
  obtain ⟨f,n,q,start,finish⟩ := j.line ha hb
  let P := vertices f n
  have ap : a ∈ P := mem_vertices.mpr ⟨0,by omega,start⟩
  have bp : b ∈ P := mem_vertices.mpr ⟨n,le_rfl,finish⟩
  obtain ⟨c,cp⟩ := q.colours
  by_cases zp : z ∈ P
  · exact ⟨P,q.sub,q.joined,ap,bp,zp,c,cp⟩
  obtain ⟨L,lu,jl,zl,dis,⟨d₀,cl₀⟩,x,xl,e,only⟩ :=
    approach j hz zp q.sub ⟨a,ap⟩
  have align : ∃ d, Proper G L d ∧ d z = c a := by
    by_cases eq : d₀ z = c a
    · exact ⟨_,cl₀,eq⟩
    · refine ⟨_,cl₀.flip,?_⟩
      revert eq
      cases d₀ z <;> cases c a <;> decide
  obtain ⟨d,cl,eq⟩ := align
  obtain ⟨A,pa,aa,ja,ca⟩ := h.arm q.sub q.joined cp lu jl cl dis xl e only zl mz ap ma eq
  obtain ⟨B,pb,bb,jb,cb⟩ := h.arm q.sub q.joined cp lu jl cl dis xl e only zl mz bp mb (eq.trans (h.same q.sub q.joined cp ap bp ma mb))
  have sp := union_subset pa pb
  have conn : Joined G (L ∪ (A ∪ B)) := by
    have combine : Joined G ((L ∪ A) ∪ (L ∪ B)) := by
      by_cases m : a ∈ L
      · exact (disjoint_left.mp dis m ap).elim
      obtain ⟨u,hu,v,hv,_,uv⟩ := ja.edge_out
        ⟨subset_union_left,fun s => m (s (mem_union_right _ aa))⟩ jl
      exact ja.union_edge jb hv (mem_union_left _ hu) uv.symm
    rwa [show L ∪ A ∪ (L ∪ B) = L ∪ (A ∪ B) by ext; simp; tauto] at combine
  refine ⟨_,union_subset lu (sp.trans q.sub),conn,mem_union_right _ (mem_union_left _ aa),
    mem_union_right _ (mem_union_right _ bb),mem_union_left _ zl,_,
    merge_colours cl (cp.mono sp) (dis.mono_right sp) ?_⟩
  intro u hu v hv edge
  exact (mem_union.mp hv).elim (fun m => ca _ hu _ m edge) (fun m => cb _ hu _ m edge)

end Growth
end AHC.Path
