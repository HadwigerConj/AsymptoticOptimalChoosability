import AsymptoticHadwiger.ReplacementContact
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {Q : Names}

/-- Ordinary neighbours of v outside B that actually see j. -/
def commonOutside (d : Data) (v j : ℕ) (B : Names) :=
  (neighbours d v ∩ neighbours d j) \ B

def conflicts (d : Data) (v : ℕ) (A : Names) :=
  insert v (A ∪ (incident d v).image Prod.fst)

theorem retained_meets (e : Extremal p F U d) (room : Room p)
    (vo : v ∈ d.O) (lab : j ∈ d.A) (adj : d.G.Adj v j)
    (act : ∀ j ∈ d.A, d.G.Adj v j → j ∈ A)
    (r : Retained p d (project {v} d.E + project {j} d.E) p.β Q) (B : Names) :
    (Q ∩ ((conflicts d v A ∪ commonOutside d v j B) ∪ B)).Nonempty := by
  by_contra bad
  have skip (x) (m : x ∈ Q) (b : x ∈ conflicts d v A) : False :=
    bad ⟨x,mem_inter.mpr ⟨m,mem_union_left _ (mem_union_left _ b)⟩⟩
  let T := Q ∩ neighbours d v
  have sub : T ⊆ Q := inter_subset_left
  have nb (x) (m : x ∈ T) : x ∈ d.O ∧ d.G.Adj v x := by
    obtain ⟨o,t⟩ := mem_neighbours.mp (mem_inter.mp m).2
    exact ⟨o,t.symm⟩
  have closed : ContainsClosed d v (conflicts d v A ∪ neighbours d v) := by
    refine ⟨mem_union_left _ (mem_insert_self _ _),?_,?_⟩
    · intro x m g
      rcases mem_union.mp m with h|h
      · exact mem_union_right _ (mem_neighbours.mpr ⟨h,g.symm⟩)
      exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (act _ h g)))
    intro t m b
    exact mem_union_left _ (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem Prod.fst (show t ∈ incident d v from mem_filter.mpr ⟨m,.inr b⟩))))
  have pass := r.insert _ (e.singleton (mem_union_left _ vo)).pass le_self_add
  rw [singleton_union] at pass
  have new : Row p d (insert v (Q \ T)) := by
    apply closed.add_row e.toValid vo (r.row.down sdiff_subset) _
      (pass.mono (insert_subset_insert _ sdiff_subset))
    rintro ⟨x,m⟩
    obtain ⟨b,h⟩ := mem_inter.mp m
    obtain ⟨q,n⟩ := mem_sdiff.mp b
    exact (mem_union.mp h).elim (skip _ q) (fun g => n (mem_inter.mpr ⟨q,g⟩))
  obtain ⟨x,m,g⟩ := replacement_contact e room vo lab adj r le_add_self sub nb
    (fun u => skip _ u (mem_insert_self _ _)) new
  refine bad ⟨x,mem_inter.mpr ⟨sub m,?_⟩⟩
  by_cases b : x ∈ B
  · exact mem_union_right _ b
  exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨(mem_inter.mp m).2,mem_neighbours.mpr ⟨(nb x m).1,g⟩⟩,b⟩))

end
end AHC.State.Sample
