import AsymptoticHadwiger.MinimumDegree
import AsymptoticHadwiger.ExteriorAccounting

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}


structure Cut (b : Boundary) (d : Data) (Y Z : Names) : Prop extends
    b.Paired d where
  toOutside : b.Outside d Y
  inner : b.H.Nonempty
  outer : (Y \ b.paired).Nonempty
  cover : d.O ⊆ b.H ∪ Y ∪ Z

theorem two_sets (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i) (A B : Names) :
    ∑ i ∈ A ∪ B, f i ≤ (∑ i ∈ A, f i) + ∑ i ∈ B, f i := by
  have k : (∑ i ∈ A ∪ B, f i) + (∑ i ∈ A ∩ B, f i) = (∑ i ∈ A, f i) + ∑ i ∈ B, f i := sum_union_inter
  linarith only [k,sum_nonneg (s := A ∩ B) (fun i _ => nn i)]

theorem due_sum_le (p : Params) (d : Data) (S : Names) :
    ∑ i ∈ S, due p d i ≤ S.card := by
  have u (i) (_ : i ∈ S) : due p d i ≤ 1 := by
    unfold due
    split
    · exact le_rfl
    exact div_le_self zero_le_one (by linarith [p.hl])
  simpa using sum_le_sum u

theorem Cut.total (g : b.Cut d Y Z) (v : Valid p F U d) :
    value p d ≤ (∑ i ∈ b.H, due p d i * d.w i) +
      (∑ i ∈ Y ∪ d.L, due p d i * d.w i) + Z.card := by
  let f (i) := due p d i * d.w i
  have sub : b.H ∪ (Y ∪ d.L) ⊆ d.live :=
    union_subset (g.inside.trans subset_union_left) (union_subset_union g.toOutside.sub Subset.rfl)
  have z : d.live \ (b.H ∪ (Y ∪ d.L)) ⊆ Z := by
    intro i hi
    obtain ⟨l,n⟩ := mem_sdiff.mp hi
    have u := (mem_union.mp l).resolve_right (fun m => n (mem_union_right _ (mem_union_right _ m)))
    exact (mem_union.mp (g.cover u)).resolve_left (fun m =>
      n (mem_union.mpr ((mem_union.mp m).imp_right (fun x => mem_union_left _ x))))
  have w : ∑ i ∈ d.live \ (b.H ∪ (Y ∪ d.L)), f i ≤ Z.card := by
    apply (sum_le_sum (s := d.live \ (b.H ∪ (Y ∪ d.L)))
      (fun _ m => v.due_le (mem_sdiff.mp m).1)).trans
    simpa using (Nat.cast_le.mpr (card_le_card z) :
      ((d.live \ (b.H ∪ (Y ∪ d.L))).card:ℝ) ≤ Z.card)
  have eq := sum_sdiff sub (f := f)
  rw [sum_union (g.toOutside.disjoint g.toPaired v).symm] at eq
  have k : value p d = ∑ i ∈ d.live, f i := (v.sum_due _).symm
  change value p d ≤ (∑ i ∈ b.H, f i) + (∑ i ∈ Y ∪ d.L, f i) + Z.card
  linarith only [eq,k,w]

theorem Cut.inner_bound (g : b.Cut d Y Z) (h : Extremal p F U d)
    (ht : 0 < p.θ) (m : x ∈ b.H) :
    value p d - lossBound p p.β (project {x} d.E) ≤
      b.H.card + (p.t:ℝ) + Z.card + (incident d x).card := by
  let S := b.H ∪ b.border ∪ Z
  let N := S ∪ partners d x
  have c : ContainsClosed d x N := by
    refine ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ m)),?_,?_⟩
    · intro y u e
      apply mem_union_left
      have contact (l : y ∈ Y ∪ d.A) : y ∈ S :=
        mem_union_left _ (mem_union_right _ (g.toOutside.touch _ m _ l e))
      rcases mem_union.mp u with o|a
      · rcases mem_union.mp (g.cover o) with l|l
        · exact mem_union_left _ (mem_union.mpr ((mem_union.mp l).imp_right
            (fun hy => g.toOutside.touch _ m _ (mem_union_left _ hy) e)))
        exact mem_union_right _ l
      exact contact (mem_union_right _ a)
    · intro e he i
      exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,Or.inr i⟩,
        if_neg (show e.1 ≠ x from fun j => (h.marks _ he).2.2.1 (j.trans i.symm))⟩)
  have u := two_sets (due p d) (fun y => (due_pos p d y).le)
  have k : ((partners d x).card:ℝ) ≤ (incident d x).card := Nat.cast_le.mpr card_image_le
  apply (h.closed_demand ht (g.inside m) c).trans
  unfold N S
  linarith only [u (b.H ∪ b.border ∪ Z) (partners d x),u (b.H ∪ b.border) Z,
    u b.H b.border,due_sum_le p d b.H,due_sum_le p d Z,
    due_sum_le p d (partners d x),k,g.toPaired.border_bound h]

theorem Cut.outer_bound (g : b.Cut d Y Z) (v : Valid p F U d) (m : x ∈ Y \ b.paired) :
    (neighbours d x).card ≤ Y.card + Z.card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨o,e⟩ := mem_neighbours.mp hy
  rcases mem_union.mp (g.cover o) with u|z
  · rcases mem_union.mp u with u|u
    · have k := g.toOutside.touch _ u x (mem_union_left _ (mem_sdiff.mp m).1) e
      have a := (mem_union.mp k).resolve_left (mem_sdiff.mp m).2
      exact (v.off (g.toOutside.sub (mem_sdiff.mp m).1) (v.active (g.active a))).elim
    exact mem_union_left _ u
  exact mem_union_right _ z
end Boundary

end
end AHC.State
