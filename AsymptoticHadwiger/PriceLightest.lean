import AsymptoticHadwiger.ChooseLightest
import AsymptoticHadwiger.LightestProfiles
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
variable (c' : ReturnCopy p d z δ L C J G cost)

theorem segment_price (a : c.Control U) (b : c'.Control U) (h : c.Comparable c')
    (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) (sub : T ⊆ c.family) (size : (T.card:ℝ) ≤ z^971+1)
    (order : ∀ v ∈ T, ∀ w ∈ c.family \ T, rounded p d v ≤ rounded p d w)
    (hv : v ∈ T) : c.price c' v ≤ p.t + z^999 := by
  obtain ⟨_,_,space,_⟩ := c.space.space
  have one : 1 ≤ z := by linarith only [space.large]
  have incl : c.family ∪ c'.family ⊆ c.family ∪ c.excluded (c.f 0) := by
    intro w m
    by_cases good : w ∈ c.family
    · exact mem_union_left _ good
    exact mem_union_right _ (c.back c' a b h
      (mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left good,good⟩))
  have both : ((c.family ∪ c'.family).card:ℝ) ≤ (c.family.card:ℝ) + (c.excluded (c.f 0)).card :=
    by exact_mod_cast (card_le_card incl).trans (card_union_le _ _)
  have half := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (c.family ∪ c'.family).card)
    (by norm_num : (0:ℝ) < 2) p.hl
  unfold price
  linarith only [c.paired a sub order hv,half,both,c.start_excluded few,size,
    one_le_pow₀ one (n:=971),pow_le_pow_right₀ one (by decide : 300 ≤ 971),
    pow_le_pow_right₀ one (by decide : 401 ≤ 971),pow_le_pow_right₀ one (by decide : 950 ≤ 971),
    power_gap space.large (by decide : 971 < 999) (by norm_num : (4:ℝ) ≤ 3000)]

theorem remain (a : c.Control U) (h : c.Comparable c') (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z)
    (sub : T ⊆ c.family) (many : z^971 ≤ (T.card:ℝ)) :
    z^970 ≤ ((T ∩ c'.family).card:ℝ) := by
  obtain ⟨_,_,space,_⟩ := c.space.space
  have one : 1 ≤ z := by linarith only [space.large]
  have le : T \ c'.family ⊆ c.family \ c'.family := sdiff_subset_sdiff sub Subset.rfl
  have small : ((T \ c'.family).card:ℝ) ≤ (c'.excluded (c'.f 0)).card +
      ((nonadj d.G c.family (c'.f 0)).card:ℝ) :=
    by exact_mod_cast (card_le_card (le.trans (c.across c' a h))).trans (card_union_le _ _)
  have eq : ((T \ c'.family).card:ℝ) + (T ∩ c'.family).card = T.card :=
    by exact_mod_cast card_sdiff_add_card_inter T c'.family
  have bad : ((nonadj d.G c.family (c'.f 0)).card:ℝ) ≤ z^300 := a.family.2.2.2.1 _ h.start
  linarith only [eq,bad,small,many,c'.start_excluded few,pow_le_pow_right₀ one (by decide : 300 ≤ 970),
    pow_le_pow_right₀ one (by decide : 401 ≤ 970),
    power_gap space.large (by decide : 970 < 971) (by norm_num : (3:ℝ) ≤ 3000)]

end ReturnCopy
end
end AHC.State.Sample
