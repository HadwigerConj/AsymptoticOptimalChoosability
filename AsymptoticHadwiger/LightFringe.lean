import AsymptoticHadwiger.LightBoundary
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- If all vertices of S weigh less than h, a neighbour of S
touching a vertex of weight at least 3h outside its neighbourhood
must see a given label seen in S but missed by that vertex. -/
theorem Growth.sees_through (g : Growth G U w hit r) (s : S ⊆ U)
    (j : Joined G S) (m : z ∈ U) (n : a ∈ U) (e : G.Adj a z)
    (away : a ∉ S) (off : ∀ v ∈ S, ¬G.Adj a v)
    (touch : ∃ x ∈ S, G.Adj x z) (seen : ∃ x ∈ S, hit i x)
    (light : ∀ v ∈ S, w v < h) (high : 3*h ≤ w a) (no : ¬hit i a) :
    hit i z := by
  by_contra miss
  have bd := g.light_contact s j m touch seen light miss
  obtain ⟨u,k,f⟩ := touch
  obtain ⟨v,t,l⟩ := seen
  obtain ⟨R,d,c,p,⟨col,b⟩,y,yR,q,only⟩ := (j.add k f).first (mem_insert_self z S)
    (P:=hit i) ⟨v,mem_insert_of_mem t,l⟩
  have yz : y ≠ z := fun eq => miss (eq ▸ q)
  have small := light y ((mem_insert.mp (d yR)).resolve_left yz)
  have out : a ∉ R := fun u => away ((mem_insert.mp (d u)).resolve_left e.ne)
  let T := (R.erase z).erase y
  have ts : T ⊆ S := fun x a => (mem_insert.mp (d (mem_erase.mp (mem_erase.mp a).2).2)).resolve_left
    (mem_erase.mp (mem_erase.mp a).2).1
  have tr : T ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨X,x,ind,half⟩ := (b.mono tr).heavy w
  have ax : a ∉ X := fun u => out (tr (x u))
  have both : G.IsIndepSet ↑(insert a X) := by
    rw [← singleton_union]
    refine independent_across (by simp [SimpleGraph.IsIndepSet]) ind ?_
    intro t u
    obtain rfl := mem_singleton.mp u
    exact fun _ h => off _ (ts (x h))
  have avoid (u) (m : u ∈ insert a X) : ¬hit i u := by
    rcases mem_insert.mp m with rfl|k
    · exact no
    exact fun l => (mem_erase.mp (x k)).1 (only _ (tr (x k)) l)
  have est := g.grow _ (insert_subset n (d.trans (insert_subset m s))) (c.add p e.symm)
    i ⟨y,mem_insert_of_mem yR,q⟩ _ (insert_subset_insert a (x.trans tr)) both avoid
  rw [sum_insert ax,sum_insert out,← sum_erase_add _ _ p,
    ← sum_erase_add _ _ (mem_erase.mpr ⟨yz,yR⟩)] at est
  have pos : 0 ≤ ∑ u ∈ X, w u := sum_nonneg fun _ h => (g.positive _ (s (ts (x h)))).le
  unfold T at half
  linarith only [est,half,small,high,bd,lt_mul_of_one_lt_left (g.positive _ m) g.factor,
    lt_mul_of_one_lt_left (g.positive _ n) g.factor,mul_nonneg (sub_nonneg.mpr g.factor.le) pos]

end
end AHC.Path
