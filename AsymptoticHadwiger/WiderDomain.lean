import AsymptoticHadwiger.ReplicaGain
import AsymptoticHadwiger.ReplicaPair
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)
variable {D : Names} {σ : ℕ → ℕ}

/-- The data needed from the domain just before the successful deletion. -/
structure Wider (D : Names) : Prop where
  rules : ProfileRules p d (z^120) D L
  pat : Patterns d L D J ⌈6/δ⌉₊
  safe : ∀ i ∈ J, ∀ x ∈ D, x ∉ exceptional d p.q (z^120) i
  minimum : MinimumOrder d p.q (z^120) L D c.P
  supply : MateSupply p d L D z

theorem replicate (wide : c.Wider D) (r : Replica p d L c.S σ)
    (into : c.S.image σ ⊆ D) (sample : Sampled d p.q (z^120) (c.S.image σ)) :
    PathPair p d (z^120) L (c.P.image σ) (c.T.image σ) (c.W.image σ) (c.S.image σ)
      (σ ∘ c.f) (σ ∘ c.g) c.n c.m (σ c.x) := by
  obtain ⟨_,_,_,ext⟩ := c.space.space
  have s := c.space.setup
  exact r.pair c.pair wide.rules into sample
    (wide.rules.effective_growth c.space.tests ext c.space.room (by linarith only [s.pos,s.rate])
      sample into wide.pat wide.safe (by rw [r.card Subset.rfl]; exact (Nat.le_add_right _ _).trans c.width))

theorem widen (wide : c.Wider D) (r : Replica p d L c.S σ) (into : c.S.image σ ⊆ D)
    (b : PathPair p d (z^120) L (c.P.image σ) (c.T.image σ) (c.W.image σ) (c.S.image σ)
      (σ ∘ c.f) (σ ∘ c.g) c.n c.m (σ c.x)) :
    EndSpace p d z δ L D (c.P.image σ) J ⌈6/δ⌉₊ (σ ∘ c.f) c.n := by
  have s := c.space.setup
  have j := r.card c.pair.ps
  have pd := b.ps.trans into
  have path := b.path
  rw [s.rate] at path
  refine ⟨⟨s.rate,s.pos,wide.rules,wide.pat,wide.safe,by rw [j]; exact s.small,pd,path,?_⟩,
    by rw [j]; exact c.space.size,by rw [j]; exact c.space.few,
    c.space.tests,c.space.room,c.space.space⟩
  intro x m samp
  refine ⟨b.path.full,?_⟩
  intro T sub con full
  rw [j]
  exact wide.minimum T (sub.trans (insert_subset m pd)) (samp.mono sub) con full

end ReturnCopy
end
end AHC.State.Sample
