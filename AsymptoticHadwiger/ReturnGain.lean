import AsymptoticHadwiger.RouteLabels
import AsymptoticHadwiger.FullExtension
import AsymptoticHadwiger.Minimal
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- If only z in the return path sees a label missed by a, growth
forces the colour class of z to outweigh the other class by more than 2w(a). -/
theorem Growth.return_gain (g : Growth G (insert a T) w hit r)
    (out : a ∉ T) (edge : G.Adj z a) (apart : ∀ x ∈ T, G.Adj x a → x = z)
    (jt : Joined G T) (col : Proper G T c)
    (zt : z ∈ T) (mz : Marked hit (insert a T) z)
    (yt : y ∈ T) (ne : z ≠ y) (my : Marked hit T y) (del : Joined G (T.erase y)) :
    ∃ E ⊆ T, G.IsIndepSet ↑E ∧ 2*w a + (∑ i ∈ T, w i) < 2*(∑ i ∈ E, w i) := by
  let E := T.filter fun i => c i = c z
  let O := T.filter fun i => c i ≠ c z
  have sub : T ⊆ insert a T := subset_insert _ _
  have t := g.restrict sub
  have same := t.same Subset.rfl jt col yt zt my (mz.mono sub)
  have m : y ∈ E := mem_filter.mpr ⟨yt,same⟩
  have e : E ⊆ T := filter_subset _ _
  have ind : G.IsIndepSet ↑E := col.side (fun b => b = c z) (fun _ _ u v => u.trans v.symm)
  have left := t.half Subset.rfl jt my yt ((erase_subset y E).trans e)
    (ind.mono (show ↑(E.erase y) ⊆ (↑E : Set ℕ) from erase_subset _ _)) (notMem_erase _ _)
  have o : O ⊆ T.erase y := by
    intro i mi
    exact mem_erase.mpr ⟨fun eq => (mem_filter.mp mi).2 (eq.symm ▸ same),(mem_filter.mp mi).1⟩
  have oi : G.IsIndepSet ↑O := col.side (fun b => b ≠ c z)
    (by intro x y; cases x <;> cases y <;> cases c z <;> simp)
  have ai : G.IsIndepSet ↑(insert a O) := by
    rw [← singleton_union]
    apply independent_across (by simp [SimpleGraph.IsIndepSet]) oi
    intro u h v l adj
    obtain rfl := mem_singleton.mp h
    obtain rfl := apart v (mem_filter.mp l).1 adj.symm
    exact (mem_filter.mp l).2 rfl
  have zm := mem_erase.mpr ⟨ne,zt⟩
  have na : z ≠ a := edge.ne
  have right := g.half (insert_subset_insert a (erase_subset y T)) (del.add zm edge)
    mz (mem_insert_of_mem zm) (insert_subset_insert a o) ai
    (by simp [O,na])
  have p : a ∉ O := fun k => out (mem_filter.mp k).1
  have b : a ∉ T.erase y := fun k => out (mem_erase.mp k).2
  rw [sum_insert p,sum_insert b] at right
  have eq : (∑ v ∈ E, w v) + (∑ v ∈ O, w v) = ∑ v ∈ T, w v :=
    sum_filter_add_sum_filter_not T (fun i => c i = c z) w
  exact ⟨E,e,ind,by linarith only [left,right,eq,add_sum_erase E w m,add_sum_erase T w yt]⟩
end
end AHC.Path
