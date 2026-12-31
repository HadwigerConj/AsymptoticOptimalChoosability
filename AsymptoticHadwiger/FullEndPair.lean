import AsymptoticHadwiger.FullEndMates
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}
namespace Frame
variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem full_pair (a : Near p d z L C P f n x) (b : Near p d z L C P f n v)
    (ne : x ≠ v) (full : CoversAt L P (f n) x)
    (cost : PairBudget p d (z^120) P x v {base f n,insert j (base f n)}) : d.G.Adj x v := by
  obtain ⟨u,h,m,un,hn⟩ := r.new_mates a v
  have l := r.path
  obtain ⟨ends,_,_⟩ := l.line.ends l.eq l.len l.growth l.left l.right
  let T := P.erase (f n)
  let S := insert v (insert h (insert u (insert x T)))
  have tp : T ⊆ P := erase_subset _ _
  have sc : S ⊆ C := insert_subset b.1 (insert_subset m.right.inside
    (insert_subset m.left.inside (insert_subset a.1 (tp.trans r.space.setup.sub))))
  have ap : f 0 ∈ T := mem_erase.mpr ⟨ends.diff,ends.left.1⟩
  have pen := l.odd_inside.1 l.penultimate.1
  have con : Joined d.G S :=
    ((((ends.right.delete ends.joined).add pen (r.edge a)).add
      (mem_insert_of_mem ap) m.av).add (mem_insert_of_mem (mem_insert_self _ _)) m.bu).add
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem pen))) (r.edge b)
  let I := insert x (insert v (base f n))
  have inc : I ⊆ S := by
    refine insert_subset (by simp [S]) (insert_subset (mem_insert_self _ _) ?_)
    exact r.base_sub.trans ((subset_insert x T).trans ((subset_insert u _).trans
      ((subset_insert h _).trans (subset_insert v _))))
  have sup : Supports p d (z^120) S I ∅ := by
    refine .inl ⟨rfl,?_⟩
    intro i e
    obtain ⟨t,w,g⟩ := r.new_full a full m i e
    exact ⟨t,mem_insert_of_mem w,g⟩
  by_contra no
  have high := r.half_pair a b ne no cost sup (by simp) sc con inc
  have out : x ∉ T := fun t => a.2.1 (tp t)
  have out' : v ∉ T := fun t => b.2.1 (tp t)
  have left : u ∉ insert x T := fun t => m.left.out (insert_subset_insert x tp t)
  have right : h ∉ insert u (insert x T) :=
    fun t => m.right.out (insert_subset_insert u (insert_subset_insert x tp) t)
  unfold S at high
  rw [sum_insert (by simp [hn.symm,un.symm,ne.symm,out']),sum_insert right,sum_insert left,
    sum_insert out,m.sameA,m.sameB] at high
  unfold T base at high
  linarith only [r.lower b,high,add_sum_erase _ (rounded p d) r.last_even,
    add_sum_erase _ (rounded p d) ends.right.1]

end Frame
end
end AHC.State.Sample
