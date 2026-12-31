import AsymptoticHadwiger.WiderDomain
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

theorem rest : c.S \ c.P = insert c.x c.W := by
  ext t
  rw [c.pair.all,mem_sdiff,mem_union,mem_insert,mem_insert]
  have no := c.pair.out
  have dis : t ∈ c.W → t ∉ c.P := fun m => disjoint_right.mp c.pair.pw m
  constructor
  · rintro ⟨h,n⟩
    exact h.imp_left fun k => k.resolve_right n
  rintro (rfl|m)
  · exact ⟨.inl (.inl rfl),no⟩
  exact ⟨.inr m,dis m⟩

theorem replicate_config (wide : c.Wider D) (r : Replica p d L c.S σ)
    (into : c.S.image σ ⊆ D) (sample : Sampled d p.q (z^120) (c.S.image σ))
    (avoid : ∀ v ∈ (c.S.image σ) \ (c.P.image σ),
      v ∉ exceptions d p.q (z^120) (c.P.image σ))
    (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) :
    ∃ j, Configuration p d (z^120) δ L D (c.P.image σ) (c.W.image σ) (c.S.image σ)
      J (σ ∘ c.f) (σ ∘ c.g) c.n c.m (σ c.x) j ∧ L j (σ c.x) := by
  have a := c.pair
  have b := c.replicate wide r into sample
  have s := c.widen wide r into b
  have small : (c.S.image σ).card + 1 ≤ ⌈6/δ⌉₊ := by
    rw [r.card Subset.rfl]
    exact c.config.small
  have seen : L c.i c.x := (c.config.cover _ c.config.priv).resolve_right fun h => by
    obtain ⟨t,m,l⟩ := h
    exact c.config.miss _ (mem_erase.mp m).2 l
  have last := a.ps a.bp
  refine b.configuration s small into sample ?_ ?_ ((r.priv a.ps last).mpr c.config.priv)
    ((r.label _ a.xs _).mpr seen) (r.away a.ws c.config.miss) ?_ wide.supply
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ((Nat.le_add_right _ _).trans small)).trans few)
  · rw [Function.comp_apply,r.erase a.ps last]
    intro t m
    obtain ⟨w,h,rfl⟩ := mem_image.mp m
    have ws := a.ps (mem_erase.mp h).2
    rw [r.adj _ ws _ a.xs,c.config.attach _ h,Function.comp_apply]
    exact ⟨congrArg σ, r.inj ws (a.ps (a.path.line.inside _ (Nat.sub_le _ _)))⟩
  · exact fun i l => (r.label _ last i).mpr (c.config.inc i ((r.label _ a.xs i).mp l))
  intro v m
  apply avoid
  rcases mem_insert.mp m with rfl|m
  · exact mem_sdiff.mpr ⟨b.xs,b.out⟩
  exact mem_sdiff.mpr ⟨b.ws m,disjoint_right.mp b.pw m⟩

end ReturnCopy
end
end AHC.State.Sample
