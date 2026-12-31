import AsymptoticHadwiger.Replica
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

omit r in
theorem vertices_eq (e : vertices f n = P) :
    vertices (σ ∘ f) n = P.image σ := by rw [← e,vertices,vertices,image_image]

theorem first (a : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (sub : P ⊆ S) (rules : ProfileRules p d y C L) (into : S.image σ ⊆ C)
    (sample : Sampled d p.q y (S.image σ))
    (gr : Growth d.G (S.image σ) (rounded p d) L (p.L-1)) :
    FirstPath d p.q y L (P.image σ) (σ ∘ f) n (rounded p d) (p.L-1) := by
  have inc : P.image σ ⊆ S.image σ := image_subset_image sub
  refine ⟨r.line sub a.line,vertices_eq a.eq,a.len,
    r.marked sub (a.line.inside _ (Nat.zero_le _)) a.left,r.marked sub (a.line.inside _ le_rfl) a.right,
    gr.restrict inc,sample.mono inc,?_,fun i _ u m => rules.actual _ (into (inc m)) i⟩
  intro i m
  obtain ⟨v,h,l⟩ := a.full i m
  exact ⟨σ v,mem_image_of_mem _ h,(r.label _ (sub h) i).mpr l⟩

theorem disjoint (u : P ⊆ S) (v : W ⊆ S) (h : Disjoint P W) :
    Disjoint (P.image σ) (W.image σ) := by
  apply disjoint_left.mpr
  intro t m b
  obtain ⟨x,a,rfl⟩ := mem_image.mp m
  obtain ⟨y,c,j⟩ := mem_image.mp b
  exact disjoint_left.mp h a (r.inj (v c) (u a) j ▸ c)

theorem off (u : P ⊆ S) (v : W ⊆ S) (h : ∀ x ∈ P, ∀ y ∈ W, ¬d.G.Adj x y) :
    ∀ x ∈ P.image σ, ∀ y ∈ W.image σ, ¬d.G.Adj x y := by
  intro x a y b e
  obtain ⟨i,k,rfl⟩ := mem_image.mp a
  obtain ⟨j,l,rfl⟩ := mem_image.mp b
  exact h i k j l ((r.adj _ (u k) _ (v l)).mp e)

omit r in
theorem parity_eq : parity (σ ∘ f) n k = (parity f n k).image σ := by
  rw [parity,parity,image_image]

end Replica
end
end AHC.State.Sample
