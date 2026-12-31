import AsymptoticHadwiger.GainTransfer
import AsymptoticHadwiger.MovedPath
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable (a : PathPair p d y L P T W S f g n m x)
include a

/-- The paths before and after the replacement have the same return path. -/
theorem move_low {P' S' : Names} {f' : ℕ → ℕ}
    (a' : PathPair p d y L P' T W S' f' g n m x)
    (low : (p.L-1)*mid p d f n < rounded p d x)
    (h : best p d S f g n m x < rounded p d (f 0)) :
    (p.L-1)*mid p d f' n < rounded p d x := by
  have b := (a.tests low).transfer (lt_of_le_of_lt (le_max_left _ _) h)
  have eq := a.eqOmega
  rw [← a.start,a'.start] at eq
  linarith only [b,eq,a'.eqOmega,mul_pos a.factor a'.omegaPos]

variable (low : (p.L-1)*mid p d f n < rounded p d x)
include low

theorem new_end (rules : ProfileRules p d y C L) (pat : Patterns d L C J k)
    (avoid : ∀ i ∈ J, ∀ t ∈ C, t ∉ exceptional d p.q y i)
    (sub : S ⊆ C) (size : S.card + ⌈1+1/((p.L-1)-1)⌉₊ ≤ k)
    (safe : ∀ t ∈ insert x W, t ∉ exceptions d p.q y {f 0,f n}) :
    NewEnd p d y L C S (evenBoth f g n m) (f 0) x (slack p d f g n m) J k := by
  have t := a.tests low
  refine ⟨rules,pat,avoid,size,sub,a.conn,a.del,a.at0,a.first,a.ind0,?_,?_,t.reserve,
    a.leftGain,fun _ h => a.private_all low rules sub safe h⟩
  · linarith only [t.factor]
  unfold slack
  linarith only [t.slack]

end PathPair
end
end AHC.State.Sample
