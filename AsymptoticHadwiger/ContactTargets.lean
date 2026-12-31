import AsymptoticHadwiger.ThinRegion
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}


def contact (L : ℕ → ℕ → Prop) (W : Names) (i : ℕ) := W.filter (L i)

def near (G : SimpleGraph ℕ) (P W : Names) := W.filter fun x => ∃ u ∈ P, G.Adj u x

def targets (d : Data) (L : ℕ → ℕ → Prop) (P Z W : Names) :=
  insert (near d.G P W \ Z)
    ((d.A.filter fun i => (contact L W i).Nonempty).image fun i => contact L W i \ Z)

theorem targets_count (d : Data) (L : ℕ → ℕ → Prop) (P Z W : Names) :
    (targets d L P Z W).card ≤ d.A.card+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (card_filter_le _ _)) 1)

theorem targets_large (adj : a ≤ (near d.G P W).card)
    (many : ∀ i ∈ d.A, (contact L W i).Nonempty → a ≤ (contact L W i).card)
    (loss : h + (Z.card:ℝ) ≤ a) :
    ∀ T ∈ targets d L P Z W, T ⊆ W \ Z ∧ h ≤ T.card := by
  have aux (I : Names) (s : I ⊆ W) (u : a ≤ I.card) : I \ Z ⊆ W \ Z ∧ h ≤ (I \ Z).card := by
    refine ⟨fun _ m => mem_sdiff.mpr ⟨s (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩,?_⟩
    linarith only [loss,u,after_delete I Z]
  intro T m
  rcases mem_insert.mp m with rfl|w
  · exact aux _ (filter_subset _ _) adj
  obtain ⟨i,mi,rfl⟩ := mem_image.mp w
  obtain ⟨u,b⟩ := mem_filter.mp mi
  exact aux _ (filter_subset _ _) (many i u b)

theorem gather (link : Joined d.G (P ∪ M))
    (get : ∀ W ∈ D, ∃ C ⊆ S, Meets d (W \ Z) (targets d L P Z W) C) :
    ∃ T ⊆ S, Joined d.G (P ∪ (M ∪ T)) ∧
      (∀ x ∈ T, ∃ W ∈ D, x ∈ W \ Z) ∧
      ∀ W ∈ D, ∀ i ∈ d.A, (contact L W i).Nonempty → ∃ x ∈ T, L i x := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simpa using link,by simp,by simp⟩
  | insert W D _ ih =>
    obtain ⟨C,s,c⟩ := get W (mem_insert_self _ _)
    obtain ⟨T,t,j,f,g⟩ := ih (fun I u => get I (mem_insert_of_mem u))
    obtain ⟨x,m⟩ := c.hit _ (mem_insert_self _ _)
    obtain ⟨e,b⟩ := mem_inter.mp m
    obtain ⟨u,p,edge⟩ := (mem_filter.mp (mem_sdiff.mp e).1).2
    refine ⟨T ∪ C,union_subset t s,?_,?_,?_⟩
    · rw [← union_assoc,← union_assoc]
      rw [← union_assoc] at j
      exact j.union_edge c.joined (mem_union_left _ (mem_union_left _ p)) b edge
    · intro y hy
      rcases mem_union.mp hy with k|k
      · obtain ⟨V,r,l⟩ := f _ k
        exact ⟨V,mem_insert_of_mem r,l⟩
      exact ⟨W,mem_insert_self _ _,c.sub k⟩
    intro V r i a h
    rcases mem_insert.mp r with rfl|k
    · obtain ⟨y,hy⟩ := c.hit _ (mem_insert_of_mem
        (mem_image_of_mem _ (mem_filter.mpr ⟨a,h⟩)))
      exact ⟨y,mem_union_right _ (mem_inter.mp hy).2,
        (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hy).1).1).2⟩
    obtain ⟨y,hy,l⟩ := g V k i a h
    exact ⟨y,mem_union_left _ hy,l⟩
end
end AHC.State.Sample
