import AsymptoticHadwiger.SubstituteClass
import AsymptoticHadwiger.LightestVertices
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

theorem initial_segment {κ : ℕ → Names} (a : c.Control U) (ix : Classes.Index p d z L C κ)
    (th : Thick d C κ z) (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z) :
    ∃ T ⊆ c.family, z^971 ≤ (T.card:ℝ) ∧ (T.card:ℝ) ≤ z^971 + 1 ∧
      (∀ v ∈ T, rounded p d v ≤ rounded p d (c.f 0)) ∧
      ∀ v ∈ T, ∀ w ∈ c.family \ T, rounded p d v ≤ rounded p d w := by
  obtain ⟨_,_,space,_⟩ := c.space.space
  let A := group C κ (c.f 0)
  let E := c.excluded (c.f 0)
  have ac := c.config.inside c.at_start
  have big : z^975 ≤ (A.card:ℝ) := (th _ ac).2
  have small : (E.card:ℝ) ≤ z^401 := c.start_excluded few
  have hz : 1 ≤ z := by linarith only [space.large]
  have many : z^971 ≤ ((A \ E).card:ℝ) := by
    linarith only [diff_le A E,big,small,pow_le_pow_right₀ hz (by decide : 401 ≤ 971),
      power_gap space.large (by decide : 971 < 975) (by norm_num : (2:ℝ) ≤ 3000)]
  let B := c.family.filter fun v => rounded p d v ≤ rounded p d (c.f 0)
  have sub : A \ E ⊆ B := by
    intro w m
    obtain ⟨wc,eq⟩ := mem_filter.mp (mem_sdiff.mp m).1
    exact mem_filter.mpr ⟨c.group_sub a ix th few m,(ix.same w wc _ ac eq).1.le⟩
  obtain ⟨T,h,num,order⟩ := lightest (rounded p d) ((Nat.ceil_le.mpr many).trans (card_le_card sub))
  refine ⟨T,h.trans (filter_subset _ _),by rw [num]; exact Nat.le_ceil _,
    by rw [num]; exact (Nat.ceil_lt_add_one (by positivity)).le,
    fun v m => (mem_filter.mp (h m)).2,?_⟩
  intro v m w b
  obtain ⟨f,o⟩ := mem_sdiff.mp b
  by_cases le : rounded p d w ≤ rounded p d (c.f 0)
  · exact order v m w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨f,le⟩,o⟩)
  exact (mem_filter.mp (h m)).2.trans (le_of_not_ge le)

end ReturnCopy
end
end AHC.State.Sample
