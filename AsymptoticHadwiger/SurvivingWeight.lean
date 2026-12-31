import AsymptoticHadwiger.InitialCopy
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {Q A : Names} {D : Images} {r : ℝ}

/-- Insert the candidate v in a retained row. Only the ordinary
neighbours of v in the row need to be deleted. -/
theorem surviving_weight (ext : Extremal p F U d) (room : Room p) (hd : 0 < δ)
    (vo : v ∈ d.O) (bo : i ∈ d.O) (act : ∀ j ∈ d.A, d.G.Adj v j → j ∈ A)
    (r : Retained p d D (p.β^2) Q) (pr : project {v} d.E ≤ D)
    (off : Disjoint Q (conflicts d v A)) (err : 1/p.u ≤ p.β^3) (little : p.β ≤ δ/16) :
    rounded p d v - δ * rounded p d i / 8 ≤
      ∑ t ∈ Q ∩ neighbours d v, rounded p d t := by
  let T := Q ∩ neighbours d v
  have closed : ContainsClosed d v (conflicts d v A ∪ neighbours d v) := by
    refine ⟨mem_union_left _ (mem_insert_self _ _),?_,?_⟩
    · intro x m e
      rcases mem_union.mp m with h|h
      · exact mem_union_right _ (mem_neighbours.mpr ⟨h,e.symm⟩)
      exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (act x h e)))
    intro e m t
    exact mem_union_left _ (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem Prod.fst (show e ∈ incident d v from mem_filter.mpr ⟨m,.inr t⟩))))
  have pass := r.insert _ (ext.singleton (mem_union_left _ vo)).pass pr
  rw [singleton_union] at pass
  have new : Row p d (insert v (Q \ T)) := by
    apply closed.add_row ext.toValid vo (r.row.down sdiff_subset) _
      (pass.mono (insert_subset_insert _ sdiff_subset))
    rintro ⟨x,m⟩
    obtain ⟨b,h⟩ := mem_inter.mp m
    obtain ⟨q,n⟩ := mem_sdiff.mp b
    exact (mem_union.mp h).elim (disjoint_left.mp off q) (fun g => n (mem_inter.mpr ⟨q,g⟩))
  have u := r.replacement ext.toValid new
  have out : v ∉ Q := disjoint_right.mp off (mem_insert_self _ _)
  have sub : T ⊆ Q := inter_subset_left
  rw [sum_insert (fun t => out (mem_sdiff.mp t).1),← sum_sdiff sub] at u
  have bound : 1/p.u * Q.card ≤ p.β^2 := by
    apply (mul_le_mul_of_nonneg_right err (Nat.cast_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_left (ext.row_size r.row) (sq_nonneg p.β)]
  change _ ≤ ∑ t ∈ T, rounded p d t
  linarith only [u,bound,mul_le_mul_of_nonneg_right little p.hb.le,
    mul_lt_mul_of_pos_left (ext.rounded_lower room bo) hd]

end
end AHC.State.Sample
