import AsymptoticHadwiger.AnchorPair
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U X Y E O : Finset ℕ} {a x y : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι}

theorem independent_across (i : G.IsIndepSet ↑X) (j : G.IsIndepSet ↑Y)
    (off : ∀ u ∈ X, ∀ v ∈ Y, ¬G.Adj u v) : G.IsIndepSet ↑(X ∪ Y) := by
  intro u hu v hv ne e
  rcases mem_union.mp hu with m|m <;> rcases mem_union.mp hv with n|n
  · exact i m n ne e
  · exact off _ m _ n e
  · exact off _ n _ m e.symm
  exact j m n ne e

/-- A bipartite connected set cannot be made full by adding vertices
that avoid one side and satisfy growth for all the missing labels. -/
theorem Growth.no_extension (h : Growth G S w hit r) (d : Disjoint D S)
    (jd : Joined G D) (j : Joined G (D ∪ S)) (m : Meets hit F S)
    (eq : E ∪ O = D) (dis : Disjoint E O) (ie : G.IsIndepSet ↑E) (io : G.IsIndepSet ↑O)
    (off : ∀ u ∈ O, ∀ v ∈ S, ¬G.Adj u v)
    (full : ∀ T ⊆ S, Joined G (D ∪ T) → Meets hit F T →
      ∀ I ⊆ D ∪ T, G.IsIndepSet ↑I → 2 * (∑ v ∈ I, w v) < ∑ v ∈ D ∪ T, w v) :
    False := by
  obtain ⟨T,t,c,q,X,x,Y,y,i,k,s,b⟩ := h.anchor_pair d jd j m
  have e : E ⊆ D := eq ▸ subset_union_left
  have o : O ⊆ D := eq ▸ subset_union_right
  have left := full T t c q (E ∪ X) (union_subset_union e x)
    (independent_across ie i (fun u hu => s u (e hu)))
  have right := full T t c q (O ∪ Y) (union_subset_union o y)
    (independent_across io k (fun u hu v hv => off u hu v (t (y hv))))
  have z := d.mono_right t
  rw [sum_union (z.mono e x),sum_union z,← eq,sum_union dis] at left
  rw [sum_union (z.mono o y),sum_union z,← eq,sum_union dis] at right
  linarith only [left,right,b]
end
end AHC.Path
