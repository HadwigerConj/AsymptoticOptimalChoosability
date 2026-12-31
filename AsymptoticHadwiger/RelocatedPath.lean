import AsymptoticHadwiger.RelocatedEdges
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Relocation
variable {w : ℕ}
  (a : PathPair p d y L P T W S f g n m x)
  (b : Relocation p d y L C P W S f n x v w)
include a b

variable (prof : ProfileRules p d y C L)
  (gr : Growth d.G (newSet P W f x v w) (rounded p d) L (p.L-1))
include prof gr

theorem new_path :
    FirstPath d p.q y L (newPath P f v w) (swapStart f v w) n (rounded p d) (p.L-1) := by
  obtain ⟨i,h,_⟩ := a.hit
  obtain ⟨j,l,m⟩ := b.miss
  have q := b.start.witnessed l b.cover m
  have r := b.start.preserved h b.left b.right
  have sub : newPath P f v w ⊆ newSet P W f x v w := (subset_insert _ _).trans subset_union_left
  exact ⟨b.start.line,b.start.path_eq,a.path.len,⟨j,q⟩,⟨i,r⟩,gr.restrict sub,
    b.sample.mono (path_sub a),NewStart.full a.path b.cover,
    fun i _ t u => prof.actual t (inside a b (sub u)) i⟩

theorem pair :
    PathPair p d y L (newPath P f v w) T W (newSet P W f x v w) (swapStart f v w) g n m x := by
  have path := new_path a b prof gr
  obtain ⟨i,hi,o⟩ := a.hit
  obtain ⟨j,hj,no⟩ := a.miss
  obtain ⟨k,hk,t⟩ := a.left
  exact ⟨path,a.line,a.eq,a.len,a.start.trans b.start.end_eq.symm,
    by rw [b.start.end_eq,a.beyond],rfl,apart a b,out a b,
    by rw [b.start.end_eq]; exact a.edge,avoid a b,off a b,
    ⟨i,b.start.preserved hi b.left b.right,o⟩,⟨j,b.start.preserved hj b.left b.right,no⟩,
    ⟨k,(b.start.families a.path path b.cover b.left k).mpr hk,t⟩,a.right,gr⟩

end Relocation
end
end AHC.State.Sample
