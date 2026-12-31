import AsymptoticHadwiger.RetainedEnds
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

structure Kept (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (C P A Y W H M : Names) (f : ℕ → ℕ) (n : ℕ) : Prop where
  left : LeftFamily p d (z^120) L P A f n
  inside : A ⊆ C
  many : ManyCopies L A (z^900)
  near : ∀ v ∈ Y ∪ H, Near p d z L C P f n v
  right : ∀ v ∈ Y, CoversAt L P (f n) v
  profiles : PartialProfiles d z L C P W f n
  attach : PartialFamily d z L P W H f n
  size : (M.card:ℝ) ≤ z^902
  keep : ∀ x ∈ C, x ∉ M → EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x →
      x ∈ Y ∨ x ∈ H
  retain : ∀ v ∈ C, v ∉ M → v ∉ P → reaches d.G v (parity f n 1) →
    Sampled d p.q (z^120) (insert v P) →
    (FullAt d.G L P (f n) (f (n-1)) v → v ∈ Y) ∧
    (FullAt d.G L P (f 0) (f 1) v → v ∈ A) ∧
    (SharesAt L P (f n) v → ¬CoversAt L P (f n) v →
      ¬SharesAt L P (f 0) v → v ∈ W)

theorem union_size (S T : Names) : ((S ∪ T).card:ℝ) ≤ S.card + (T.card:ℝ) := by
  exact_mod_cast card_union_le S T

variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem loss_total (a b c e : ℕ → Prop) :
    (((discard C κ z a ∪ discard C κ z b) ∪
      (discard C κ z c ∪ discard C κ z e)).card:ℝ) ≤ z^902 := by
  let X := discard C κ z
  obtain ⟨_,_,s,_⟩ := r.space.space
  have h := union_size (X a ∪ X b) (X c ∪ X e)
  have i := union_size (X a) (X b)
  have j := union_size (X c) (X e)
  unfold X at h i j
  linarith only [h,i,j,r.losses a,r.losses b,r.losses c,r.losses e,
    power_gap s.large (by decide : 901 < 902) (by norm_num : (4:ℝ) ≤ 3000)]

end Frame
end
end AHC.State.Sample
