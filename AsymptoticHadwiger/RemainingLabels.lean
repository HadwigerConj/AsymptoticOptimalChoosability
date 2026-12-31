import AsymptoticHadwiger.SelectCandidate
import AsymptoticHadwiger.NewCount
import AsymptoticHadwiger.MovedPath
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


def remainingLabels (L : ℕ → ℕ → Prop) (P W : Names) (a : ℕ) : Set ℕ :=
  {l | PrivateAt L P a l ∧ ∀ t ∈ W, ¬L l t}

/-- The label preselected for the short list from Lemma 22 misses
every reached piece. The witness from Lemma 21 need not be actual at v. -/
theorem SelectedAt.actual {a : ℕ}
    (sel : SelectedAt d L (remainingLabels L P W a) pieces k v)
    (mv : MovedPath p d y δ L C P S N a v j J) (sub : W ⊆ N) (out : v ∉ W)
    (missing : ∃ l ∈ misses d N, ∀ B ∈ pieces, cost ≤ (hood d.G B v).card →
      ∀ x ∈ B, ¬L l x)
    (count : (reachedNew d.G L P W a v pieces cost).card < k) :
    ∃ l ∈ remainingLabels L P W a, d.G.Adj v l ∧
      ∀ B ∈ pieces, cost ≤ (hood d.G B v).card → ∀ x ∈ B, ¬L l x := by
  obtain ⟨l,m,miss⟩ := missing
  have priv := mv.first.priv _ m
  have mem : l ∈ remainingLabels L P W a := by
    refine ⟨(mv.families _).mp ⟨priv.1,fun t h => priv.2 t (mv.sub h)⟩,?_⟩
    intro t h u
    exact out (priv.2 t (sub h) u ▸ h)
  have avoid : UnseenIn L (remainingLabels L P W a)
      (reachedNew d.G L P W a v pieces cost) l := by
    refine ⟨mem,?_⟩
    rintro B h ⟨x,b,r⟩
    exact miss B (mem_filter.mp h).1 (mem_filter.mp h).2.1 x b r
  obtain ⟨i,⟨hi,no⟩,adj⟩ := sel _ (filter_subset _ _) count.le ⟨l,avoid⟩
  refine ⟨i,hi,adj,?_⟩
  intro B h c x b e
  exact no B (mem_filter.mpr ⟨h,c,i,hi.1,hi.2,x,b,e⟩) ⟨x,b,e⟩

end
end AHC.State.Sample
