import AsymptoticHadwiger.ReplicaDesignation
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

theorem transport (wide : c.Wider D) (r : Replica p d L c.S σ)
    (into : c.S.image σ ⊆ D) (sample : Sampled d p.q (z^120) (c.S.image σ))
    (avoid : ∀ v ∈ (c.S.image σ) \ (c.P.image σ),
      v ∉ exceptions d p.q (z^120) (c.P.image σ))
    (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) :
    ∃ b : ReturnCopy p d z δ L D J G cost,
      b.S = c.S.image σ ∧ b.P = c.P.image σ ∧ b.f 0 = σ (c.f 0) := by
  have a := c.replicate wide r into sample
  obtain ⟨j,t,_⟩ := c.replicate_config wide r into sample avoid few
  have gain := c.gain.trans (r.best_eq c.pair).symm
  have loss := c.loss.trans (r.slack_eq c.pair a).symm
  let b : ReturnCopy p d z δ L D J G cost :=
    ⟨_,_,_,_,_,_,_,_,_,j,a,t,gain,loss,by rw [r.card Subset.rfl]; exact c.size,
      c.widen wide r into a,wide.supply,by rw [r.card c.pair.ps]; exact wide.minimum⟩
  exact ⟨b,rfl,rfl,rfl⟩

theorem larger_domain (wide : c.Wider D) (sub : C ⊆ D) (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) :
    ∃ b : ReturnCopy p d z δ L D J G cost,
      b.S = c.S ∧ b.P = c.P ∧ b.f 0 = c.f 0 := by
  have rep : Replica p d L c.S id :=
    ⟨Set.injOn_id _,fun _ _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ _ => Iff.rfl⟩
  have tr := c.transport wide rep
  rw [image_id,image_id] at tr
  refine tr (c.config.inside.trans sub) c.config.sampled ?_ few
  rw [c.rest]
  exact c.config.safe

end ReturnCopy
end
end AHC.State.Sample
