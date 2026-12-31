import AsymptoticHadwiger.FamilyBoundary
import AsymptoticHadwiger.SeparatorProof
namespace AHC.State
open Finset
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {H W S T I J P Y Z : Names} {x y i j : ℕ} {q a b z : ℝ}
  {G : SimpleGraph ℕ} {f : ℕ → ℕ}


variable {R : Images}

def Isolated (p : Params) (d : Data) (W I : Names) (R : Images) : Prop :=
  ∀ Q, Row p d Q → Pass p.q p.θ (d.E + keep R) Q → (Q ∩ (W ∪ I)).card ≤ 1

theorem Family.no_cut (fam : Family d p.q a b W I) (v : Extremal p F U d)
    (cut : Boundary.NoCut p U d) (na : 0 ≤ a) (nb : 0 ≤ b)
    (small : Z.card + (b^2 + (a * (p.R * p.ρ))^2) ≤ (p.t:ℝ)^(0.99998:ℝ))
    (sub : H ⊆ d.O) (ne : H.Nonempty) (dis : Disjoint H W) (valid : Disjoint W Z)
    (out : ∃ x ∈ d.O, x ∉ H ∧ x ∉ W ∧ x ∉ Z)
    (outside : ∀ x ∈ H, ∀ y ∈ d.O, d.G.Adj x y → y ∈ H ∨ y ∈ W ∨ y ∈ Z)
    (labels : ∀ x ∈ H, ∀ i ∈ d.A, d.G.Adj x i → i ∈ I)
    (ad : Admissible p U R) (cost' : cost p.q R ≤ (p.t:ℝ)^(0.9:ℝ))
    (rows : Isolated p d W I R) : False := by
  obtain ⟨B,k,h,i,s,c⟩ := fam.pair v na nb sub dis
  let T := Z ∪ (W \ B.paired)
  let Y := d.O \ (H ∪ T)
  have sz : (T.card:ℝ) ≤ (p.t:ℝ)^(0.99998:ℝ) := by
    have u : (T.card:ℝ) ≤ Z.card + ((W \ B.paired).card:ℝ) := by
      exact_mod_cast card_union_le Z (W \ B.paired)
    linarith only [small,c,u]
  have : B.Outside d Y := by
    refine ⟨sdiff_subset,?_,?_,?_⟩
    · intro x m
      refine mem_sdiff.mpr ⟨k.ordinary m,?_⟩
      simp only [T,mem_union,mem_sdiff,not_or]
      exact ⟨disjoint_right.mp dis (s m),disjoint_left.mp valid (s m),fun z => z.2 m⟩
    · rw [h]
      exact disjoint_left.mpr fun _ m r => (mem_sdiff.mp m).2 (mem_union_left _ r)
    intro x m y n e
    rw [Boundary.border,i]
    rw [h] at m
    rcases mem_union.mp n with r|r
    · obtain ⟨u,w⟩ := mem_sdiff.mp r
      rcases outside x m y u e with t|t|t
      · exact (w (mem_union_left _ t)).elim
      · exact mem_union_left _ (by_contra fun l => w (mem_union_right _
          (mem_union_right _ (mem_sdiff.mpr ⟨t,l⟩))))
      exact (w (mem_union_right _ (mem_union_left _ t))).elim
    exact mem_union_right _ (labels x m y r e)
  refine cut B Y T R ⟨k,this,h.symm ▸ ne,?_,?_⟩ sz ad cost' ?_
  · obtain ⟨x,m,u,w,r⟩ := out
    exact ⟨x,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,by simp [u,T,r,w]⟩,fun l => w (s l)⟩⟩
  · rw [h]
    intro x m
    simp only [Y,mem_union,mem_sdiff]
    tauto
  intro Q q row
  rw [Boundary.border,i]
  exact (card_le_card (inter_subset_inter Subset.rfl (union_subset_union s Subset.rfl))).trans
    (rows Q q row)
end
end AHC.State
