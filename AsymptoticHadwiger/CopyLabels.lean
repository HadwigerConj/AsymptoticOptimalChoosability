import AsymptoticHadwiger.TwinDemand
import AsymptoticHadwiger.FirstTable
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

theorem labels (rep : J ⊆ ↑B) (count : (B.card:ℝ) ≤ z^21) :
    ∃ P : Names, misses d c.S ∪ J ⊆ ↑P ∧ (P.card:ℝ) ≤ z^140 := by
  obtain ⟨F,U,space,ext⟩ := c.space.space
  let Z := d.A.filter fun i => c.f 0 ∈ exceptional d p.q (z^120) i
  have sub : misses d c.S ⊆ (↑Z : Set ℕ) :=
    fun i m => mem_filter.mpr ⟨m.1,(c.config.miss_data m).2.1⟩
  have h := space.large
  have nz : 0 < z := by linarith
  have b : (Z.card:ℝ) ≤ z^122 :=
    (memberships ext (by positivity : 0 ≤ z^120) (c.config.sampled.sub (c.pair.ps c.pair.ap))).trans
      space.exception_bound
  refine ⟨Z ∪ B,?_,?_⟩
  · rw [coe_union]
    exact Set.union_subset_union sub rep
  have g : ((Z ∪ B).card:ℝ) ≤ Z.card + (B.card:ℝ) := by exact_mod_cast card_union_le Z B
  linarith only [b,count,g,pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 21 ≤ 122),
    power_gap h (by decide : 122 < 140) (by norm_num : (2:ℝ) ≤ 3000)]

end ReturnCopy
end
end AHC.State.Sample
