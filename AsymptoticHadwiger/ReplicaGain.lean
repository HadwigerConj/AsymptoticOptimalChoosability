import AsymptoticHadwiger.ReplicaPath
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

open PathPair
namespace Replica
variable {σ : ℕ → ℕ} (r : Replica p d L S σ)
include r

theorem wt_eq (h : P ⊆ S) : ∑ u ∈ P.image σ, rounded p d u = ∑ u ∈ P, rounded p d u := by
  rw [sum_image (r.onSet h)]
  exact sum_congr rfl fun u m => r.weight _ (h m)

theorem gain_eq (h : P ⊆ S) (b : W ⊆ S) :
    excess p d (P.image σ) (W.image σ) = excess p d P W := by
  rw [excess,excess,r.wt_eq h,r.wt_eq b]

variable (a : PathPair p d y L P T W S f g n m x)
include a

theorem both_eq :
    evenBoth (σ ∘ f) (σ ∘ g) n m = (evenBoth f g n m).image σ := by
  rw [evenBoth,evenBoth,parity_eq,parity_eq,Function.comp_apply,r.erase (a.et.trans a.ts)
    (a.ps a.bp),image_union]

theorem second_eq :
    evenOdd (σ ∘ f) (σ ∘ g) n m (σ x) = (evenOdd f g n m x).image σ := by
  rw [evenOdd,evenOdd,parity_eq,parity_eq,Function.comp_apply,r.erase (a.ep.trans a.ps)
    (a.ps a.bp),image_insert,image_union]

theorem best_eq :
    PathPair.best p d (S.image σ) (σ ∘ f) (σ ∘ g) n m (σ x) = PathPair.best p d S f g n m x := by
  rw [PathPair.best,PathPair.best,r.both_eq a,r.second_eq a,Function.comp_apply,
    r.erase Subset.rfl (a.ts a.ut),r.gain_eq Subset.rfl (a.first.trans (erase_subset _ _)),
    r.gain_eq (erase_subset _ _) (a.second.trans (erase_subset _ _))]

theorem slack_eq (b : PathPair p d y L (P.image σ) (T.image σ) (W.image σ) (S.image σ)
    (σ ∘ f) (σ ∘ g) n m (σ x)) :
    PathPair.slack p d (σ ∘ f) (σ ∘ g) n m = PathPair.slack p d f g n m := by
  have sub := a.first.trans (erase_subset _ _)
  apply neg_injective
  rw [← b.leftGain,← a.leftGain,r.both_eq a,Function.comp_apply,
    r.erase Subset.rfl a.xs,r.erase sub (a.ps a.ap),
    r.gain_eq (erase_subset _ _) ((erase_subset _ _).trans sub)]

end Replica
end
end AHC.State.Sample
