import AsymptoticHadwiger.EndLossSet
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

theorem end_partition (part : Classes.Pieces p d z L (far d C (parity f n 1)) Z pieces)
    (lim : (⌈1/p.β⌉₊:ℝ) ≤ z^2) :
    ∃ A Y W H M, EndPartition p d z L C P A Y W H M pieces f n ∧
      ((Sample.profile d L (f n)).card:ℝ) + Y.card / p.L ≤ p.t + z^950 := by
  obtain ⟨A,Y,W,H,T,k⟩ := r.groups
  obtain ⟨M,pieces',small,pen,keep⟩ := r.loss_set part k.size
  have near (v) (m : v ∈ Y) := k.near v (mem_union_left H m)
  have yc : Y ⊆ C := fun _ m => (near _ m).1
  have right (v) (m : v ∈ Y) : profileLe L (f n) v :=
    r.profile (near _ m).1 (near _ m).2.1 (near _ m).2.2.1 ⟨k.right _ m,(near _ m).2.2.2.2⟩
  obtain ⟨E,pair,size,few⟩ := r.pairs k.profiles k.near (by
    intro v m h
    exact k.attach.sub ((mem_union.mp m).resolve_left fun a => h (k.right _ a)))
  refine ⟨A,Y,W,H,M,⟨pieces',part.regions,part.freq,(Nat.cast_le.mpr part.count).trans lim,
    small,⟨?_⟩,?_,k.profiles,k.attach,k.left,k.inside,k.many,right,yc,pen,part.thick,
    E,⟨fun x m => (pair.few x m).trans (le_add_of_nonneg_right zero_le_one),
      pair.tests,pair.pair⟩,size,few⟩,r.demand (pair.mono subset_union_left) yc right⟩
  · intro v c o out touch
    obtain ⟨a,s⟩ := keep _ c o out
    exact ⟨s,k.retain _ c a out touch s⟩
  intro v c o e
  exact k.keep v c (keep v c o e.1).1 e

end Frame
end
end AHC.State.Sample
