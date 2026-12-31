import AsymptoticHadwiger.PrefixEven
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {d : ℕ → Bool}

/-- Select the prefix before the return path meets the minimal set.
The hypotheses only require a bipartite graph in place of the return path. -/
theorem Growth.prefix_sides (g : Growth G (insert x (insert b U)) w hit r)
    (ju : Joined G (insert b U)) (col : Proper G (insert b U) c)
    (touch : ∃ v ∈ U, G.Adj v x)
    (xt : x ∈ T) (bt : b ∉ T) (sub : T ⊆ insert x U)
    (jt : Joined G T) (del : Joined G (T.erase x) ∨ T = {x})
    (ct : Proper G T d)
    (mb : Marked hit (insert x (insert b U)) b) (mx : Marked hit (insert x (insert b U)) x) :
    ∃ S ⊆ U, Disjoint S T ∧ Joined G (insert b S) ∧ Joined G (insert b S ∪ T) ∧
      ∃ E ⊆ S, G.IsIndepSet ↑(S \ E) ∧ G.IsIndepSet ↑(insert b E) ∧
        ∀ u ∈ insert b E, ∀ v ∈ T.filter (fun t => d t = d x), ¬G.Adj u v := by
  obtain ⟨v,m,e⟩ := touch
  obtain ⟨R,ru,j,br,dis,t,y,⟨a,h,adj⟩,only⟩ :=
    ju.first_neighbour (mem_insert_self _ _) bt ⟨v,mem_insert_of_mem m,x,xt,e⟩
  have all := union_subset (ru.trans (subset_insert x _))
    (sub.trans (insert_subset_insert x (subset_insert b U)))
  have tr : T.erase x ⊆ insert b U :=
    fun _ m => mem_insert_of_mem ((mem_insert.mp (sub (mem_erase.mp m).2)).resolve_left
      (mem_erase.mp m).1)
  have avoid := (g.restrict all).prefix_even j jt del (col.mono (union_subset ru tr))
    ct dis br xt (mb.mono all) (mx.mono all) only
  let E := R.filter fun t => c t = c b
  have be : b ∈ E := mem_filter.mpr ⟨br,rfl⟩
  have r : R.erase b ⊆ U := fun _ m =>
    (mem_insert.mp (ru (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
  refine ⟨R.erase b,r,dis.mono_left (erase_subset _ _),by rwa [insert_erase br],
    by rw [insert_erase br]; exact j.union_edge jt y h adj,
    E.erase b,erase_subset_erase _ (filter_subset _ _),?_⟩
  rw [insert_erase be]
  have p := col.mono ru
  refine ⟨?_,p.side (fun z => z = c b) (fun _ _ a b => a.trans b.symm),?_⟩
  · have q := p.side (fun z => z ≠ c b)
      (by intro i j; cases i <;> cases j <;> cases c b <;> simp)
    apply q.mono
    intro i m
    obtain ⟨h,l⟩ := mem_sdiff.mp m
    obtain ⟨n,v⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨v,fun eq => l (mem_erase.mpr ⟨n,mem_filter.mpr ⟨v,eq⟩⟩)⟩
  intro u m v n
  exact avoid _ (mem_filter.mp m).1 (mem_filter.mp m).2 _ (mem_filter.mp n).1 (mem_filter.mp n).2
end
end AHC.Path
