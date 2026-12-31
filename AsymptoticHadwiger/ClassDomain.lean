import AsymptoticHadwiger.SecondReplica
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



variable {κ : ℕ → Names} {D : Names}

theorem Classes.Index.mates (ix : Classes.Index p d z L C κ) (th : ReturnCopy.Thick d C κ z)
    (hz : 1 ≤ z) : MateSupply p d L C z := by
  intro a ac
  let A := ReturnCopy.group C κ a
  let W := A.filter (d.G.Adj a)
  have size : z^940 < (W.card:ℝ) := by
    by_contra! h
    obtain ⟨v,m,e⟩ := ((th _ ac).1 W h).2 a (mem_filter.mpr ⟨ac,rfl⟩)
    obtain ⟨b,u⟩ := mem_sdiff.mp m
    exact u (mem_filter.mpr ⟨b,e⟩)
  refine ⟨W,(filter_subset _ _).trans (filter_subset _ _),
    (pow_le_pow_right₀ hz (by decide : 900 ≤ 940)).trans size.le,?_⟩
  intro v m
  obtain ⟨a',e⟩ := mem_filter.mp m
  obtain ⟨vc,r⟩ := mem_filter.mp a'
  have j := ix.same _ vc a ac r
  exact ⟨e,j.1,fun i => (j.2 i).mpr⟩

theorem Classes.Index.restrict (ix : Classes.Index p d z L D κ) (sub : C ⊆ D) :
    Classes.Index p d z L C κ :=
  ⟨sub.trans ix.inside,(Nat.cast_le.mpr (card_le_card (image_subset_image sub))).trans ix.count,
    fun x h v m => ix.same x (sub h) v (sub m)⟩

theorem ProfileRules.restrict (rules : ProfileRules p d y D L) (sub : C ⊆ D) :
    ProfileRules p d y C L :=
  ⟨sub.trans rules.sub,fun x m => rules.active x (sub m),fun x m => rules.sees x (sub m),
    fun x m => rules.actual x (sub m),fun x m => rules.separate x (sub m)⟩

theorem Patterns.restrict (pat : Patterns d L D J k) (sub : C ⊆ D) :
    Patterns d L C J k :=
  ⟨pat.active,fun i x m => pat.labels i x (sub m),fun S m => pat.copy S (m.trans sub)⟩

structure Domains (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop)
    (C D B : Names) (κ : ℕ → Names) : Prop where
  sub : C ⊆ D
  ix : Classes.Index p d z L D κ
  large : ReturnCopy.Thick d D κ z
  small : ReturnCopy.Thick d C κ z
  rules : ProfileRules p d (z^120) D L
  pat : Patterns d L D ↑B ⌈6/δ⌉₊
  safe : ∀ i ∈ B, ∀ x ∈ D, x ∉ exceptional d p.q (z^120) i
  count : (B.card:ℝ) ≤ z^21
  thin : ((d.O \ C).card:ℝ) ≤ 2*z^993
  many : Repeated p d z C D κ ⌈6/δ⌉₊

end
end AHC.State.Sample
