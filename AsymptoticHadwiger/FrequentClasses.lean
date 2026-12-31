import AsymptoticHadwiger.NoMovedPath
import AsymptoticHadwiger.SamplingPieces
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {B' A R : Names} {D E : Finset Names} {K : ℕ → Names}

namespace Classes
variable {h : ℝ}

variable {threshold : ℝ}

def fibre (K : ℕ → Names) (W A : Names) := W.filter fun x => K x = A

def frequent (K : ℕ → Names) (W : Names) (threshold : ℝ) :=
  W.filter fun x => threshold ≤ ((fibre K W (K x)).card:ℝ)

theorem sub : frequent K W threshold ⊆ W := filter_subset _ _

theorem many (m : x ∈ frequent K W threshold) :
    threshold ≤ ((fibre K (frequent K W threshold) (K x)).card:ℝ) := by
  have q := (mem_filter.mp m).2
  apply q.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t e
  obtain ⟨b,l⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨b,by rw [l];exact q⟩,l⟩

theorem cost (pos : 0 ≤ threshold) (s : W ⊆ C) (size : ((C.image K).card:ℝ) ≤ z) :
    ((W \ frequent K W threshold).card:ℝ) ≤ z*threshold := by
  let R := (C.image K).filter fun B => ((fibre K W B).card:ℝ) < threshold
  have inc : W \ frequent K W threshold ⊆ R.biUnion (fibre K W) := by
    intro x m
    obtain ⟨w,n⟩ := mem_sdiff.mp m
    have b : ((fibre K W (K x)).card:ℝ) < threshold :=
      lt_of_not_ge fun t => n (mem_filter.mpr ⟨w,t⟩)
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (s w),b⟩,mem_filter.mpr ⟨w,rfl⟩⟩
  have bound := sum_le_sum (s:=R) fun b m => (mem_filter.mp m).2.le
  rw [sum_const,nsmul_eq_mul] at bound
  refine le_trans ?_ (bound.trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_filter_le _ _)).trans size) pos))
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card inc).trans card_biUnion_le)

end Classes
end
end AHC.State.Sample
