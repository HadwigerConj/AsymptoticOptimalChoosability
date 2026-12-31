import AsymptoticHadwiger.PatternLoss
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
namespace Classes

theorem Groups.domain (a : Groups p d z δ C κ)
    (space : SamplingSpace p U z) (ext : Extremal p F U d)
    (test : TestBounds p (z^120) z) (room : Room p)
    (le : (p.t:ℝ)^(8*(δ^2/25)) ≤ z)
    (pat : Patterns d (classProfile d κ) C ↑B ⌈6/δ⌉₊) (count : (B.card:ℝ) ≤ z^21) :
    ∃ V, BaseDomain p d z δ (classProfile d κ) V B κ := by
  let E := B.biUnion (exceptional d p.q (z^120))
  have loss : (E.card:ℝ) ≤ z^143 := label_loss space ext pat.active count
  have one : 1 ≤ z := by linarith only [space.large]
  have sub : C \ E ⊆ C := sdiff_subset
  refine ⟨C \ E,(a.index le).restrict sub,?_,(a.rules space ext test room).restrict sub,
    pat.restrict sub,?_,count,?_,(Nat.cast_le.mpr (card_le_card (image_subset_image sub))).trans a.count⟩
  · intro V h m
    have b : C \ V ⊆ E ∪ ((C \ E) \ V) := by
      intro x u
      obtain ⟨c,n⟩ := mem_sdiff.mp u
      by_cases e : x ∈ E
      · exact mem_union_left _ e
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨c,e⟩,n⟩)
    have s : ((C \ V).card:ℝ) ≤ (E.card:ℝ) + ((C \ E) \ V).card :=
      by exact_mod_cast (card_le_card b).trans (card_union_le _ _)
    exact a.thick space.large (h.trans sub) (by
      linarith only [s,loss,m,pow_le_pow_right₀ one (by decide : 143 ≤ 620),
        power_gap space.large (by decide : 620 < 621) (by norm_num : (2:ℝ) ≤ 3000)])
  · intro i m x h b
    exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i,m,b⟩)
  have b : d.O \ (C \ E) ⊆ (d.O \ C) ∪ E := by
    intro x h
    obtain ⟨o,n⟩ := mem_sdiff.mp h
    by_cases e : x ∈ E
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨o,fun c => n (mem_sdiff.mpr ⟨c,e⟩)⟩)
  have s : ((d.O \ (C \ E)).card:ℝ) ≤ ((d.O \ C).card:ℝ)+E.card :=
    by exact_mod_cast (card_le_card b).trans (card_union_le _ _)
  linarith only [s,loss,a.thin,pow_le_pow_right₀ one (by decide : 143 ≤ 992),
    power_gap space.large (by decide : 992 < 993) (by norm_num : (2:ℝ) ≤ 3000)]

end Classes
end
end AHC.State.Sample
