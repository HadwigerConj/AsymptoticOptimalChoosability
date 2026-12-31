import AsymptoticHadwiger.CompareSubstitutes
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

/-- Choose a prescribed number of lightest vertices, breaking ties arbitrarily. -/
theorem lightest (w : ℕ → ℝ) (hn : n ≤ S.card) :
    ∃ T ⊆ S, T.card = n ∧ ∀ v ∈ T, ∀ u ∈ S \ T, w v ≤ w u := by
  obtain ⟨A,s,m⟩ := exists_subset_card_eq hn
  obtain ⟨T,h,min⟩ := exists_min_image (S.powersetCard n) (fun X => ∑ v ∈ X, w v)
    ⟨A,mem_powersetCard.mpr ⟨s,m⟩⟩
  obtain ⟨sub,num⟩ := mem_powersetCard.mp h
  refine ⟨T,sub,num,?_⟩
  intro v vt u us
  obtain ⟨b,c⟩ := mem_sdiff.mp us
  have out : u ∉ T.erase v := fun q => c (mem_erase.mp q).2
  have q := min (insert u (T.erase v)) (mem_powersetCard.mpr
    ⟨insert_subset b ((erase_subset _ _).trans sub),by
      rw [card_insert_of_notMem out,card_erase_add_one vt,num]⟩)
  rw [sum_insert out] at q
  linarith only [q,add_sum_erase T w vt]

theorem diff_le (S T : Names) :
    (S.card:ℝ) ≤ ((S \ T).card:ℝ) + T.card := by
  exact_mod_cast (card_sdiff_add_card_inter S T).symm.le.trans
    (Nat.add_le_add_left (card_le_card inter_subset_right) _)

end ReturnCopy
end
end AHC.State.Sample
