import AsymptoticHadwiger.DomainRegion
import AsymptoticHadwiger.MeetRepresentatives
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
/-- Properties of the domain just after removal of the exceptional sets
of the chosen representatives. -/
structure BaseDomain (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop)
    (C B : Names) (κ : ℕ → Names) : Prop where
  ix : Classes.Index p d z L C κ
  thick : ∀ A ⊆ C, ((C \ A).card:ℝ) ≤ z^620 → ReturnCopy.Thick d A κ z
  rules : ProfileRules p d (z^120) C L
  pat : Patterns d L C ↑B ⌈6/δ⌉₊
  safe : ∀ i ∈ B, ∀ x ∈ C, x ∉ exceptional d p.q (z^120) i
  count : (B.card:ℝ) ≤ z^21
  thin : ((d.O \ C).card:ℝ) ≤ z^993
  classes : ((C.image κ).card:ℝ) ≤ (p.t:ℝ)^(8*(δ^2/25))

namespace BaseDomain
variable (base : BaseDomain p d z δ L C B κ)
include base


theorem loss (big : 3000 ≤ z) (l : ((C \ A).card:ℝ) ≤ z^620) :
    ((d.O \ A).card:ℝ) ≤ 2*z^993 := by
  have sub : d.O \ A ⊆ (d.O \ C) ∪ (C \ A) := by
    intro v m
    obtain ⟨o,n⟩ := mem_sdiff.mp m
    by_cases vc : v ∈ C
    · exact mem_union_right _ (mem_sdiff.mpr ⟨vc,n⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨o,vc⟩)
  have s : ((d.O \ A).card:ℝ) ≤ ((d.O \ C).card:ℝ) + (C \ A).card :=
    by exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  linarith only [s,l,base.thin,pow_le_pow_right₀ (by linarith only [big] : 1 ≤ z) (by decide : 620 ≤ 993)]

theorem domains (big : 3000 ≤ z) (ad : A ⊆ D) (dc : D ⊆ C) (l : ((C \ A).card:ℝ) ≤ z^620)
    (many : Repeated p d z A D κ ⌈6/δ⌉₊) : Domains p d z δ L A D B κ := by
  have sub : C \ D ⊆ C \ A := sdiff_subset_sdiff Subset.rfl ad
  exact ⟨ad,base.ix.restrict dc,base.thick _ dc ((Nat.cast_le.mpr (card_le_card sub)).trans l),
    base.thick _ (ad.trans dc) l,base.rules.restrict dc,base.pat.restrict dc,
    fun i m v n => base.safe i m v (dc n),base.count,base.loss big l,many⟩

end BaseDomain
end
end AHC.State.Sample
