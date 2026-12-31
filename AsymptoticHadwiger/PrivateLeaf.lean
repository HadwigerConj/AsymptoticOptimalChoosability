import AsymptoticHadwiger.PrivateWeights
import AsymptoticHadwiger.EndArm
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- Adding a private leaf to a private vertex cannot leave another
private vertex in the original graph. -/
theorem Growth.private_leaf (g : Growth G (insert b U) w hit r)
    (nb : b ∉ U) (j : Joined G U) (aU : a ∈ U) (zU : z ∈ U)
    (ma : Marked hit (insert b U) a) (mb : Marked hit (insert b U) b)
    (mz : Marked hit U z) (e : G.Adj b z) (only : ∀ x ∈ U, G.Adj b x → x = z) :
    False := by
  obtain ⟨f,n,l,u,v⟩ := j.line aU zU
  obtain ⟨c,col⟩ := l.colours
  have aV := (mem_vertices.mpr ⟨0,Nat.zero_le _,u⟩ : a ∈ vertices f n)
  have zV := (mem_vertices.mpr ⟨n,le_rfl,v⟩ : z ∈ vertices f n)
  have sub := subset_insert b U
  have eq := (g.restrict sub).same l.sub l.joined col aV zV (ma.mono sub) mz
  have out : b ∉ vertices f n := fun k => nb (l.sub k)
  have c' := col.insert out (k := !(c z)) (by
    intro i m h
    rw [only i (l.sub m) h.symm]; cases c z <;> decide)
  have bad := g.same (insert_subset_insert b l.sub) (l.joined.add zV e.symm) c'
    (mem_insert_of_mem aV) (mem_insert_self _ _) ma mb
  have ne : a ≠ b := by rintro rfl; contradiction
  simp [withColour,ne,eq] at bad

/-- A path from b to a private vertex cannot pass through light
vertices. If the only other exit is z, the edge bz is forced. -/
theorem Growth.force_edge (g : Growth G U w hit (1+δ)) (j : Joined G U)
    (mb : Marked hit U b) (ma : Marked hit U a)
    (bU : b ∈ U) (aU : a ∈ U) (ne : b ≠ a)
    (low : ∀ x ∈ U, G.Adj b x → x ≠ z → w x ≤ δ*w b) : G.Adj b z := by
  obtain ⟨_,T,t,c,u,v,r⟩ := g.private_route j bU aU mb ma ne
  have sub : {b} ⊂ T := ⟨singleton_subset_iff.mpr u,fun l => ne (mem_singleton.mp (l v)).symm⟩
  obtain ⟨p,m,x,l,_,e⟩ := c.edge_out sub (.single _)
  obtain rfl := mem_singleton.mp m
  by_contra n
  have d := low x (t l) e (by rintro rfl; contradiction)
  linarith only [r x l,d]
end
end AHC.Path
