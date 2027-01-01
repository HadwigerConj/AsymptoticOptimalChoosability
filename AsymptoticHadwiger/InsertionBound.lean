import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.CommonDemand
import AsymptoticHadwiger.MinimumDegree
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

open Real Filter
variable {ε : ℝ}

/-- The insertion bound used at the last end of the path in Section 6
and at the new first end in Section 10. -/
theorem eventual_common_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
      (1+ε/2)*t < value p d → ∀ {v j : ℕ} {A B : Names},
      v ∈ d.O → j ∈ d.A → d.G.Adj v j → (∀ i ∈ d.A, d.G.Adj v i → i ∈ A) →
      B ⊆ d.O → (A.card:ℝ) + B.card / p.L ≤ t + ε*t/8 →
      ε*t/4 ≤ (commonOutside d v j B).card := by
  filter_upwards [rates₀.room hd (by linarith only [hs]),
    rates₀.common] with t room large
  intro ht p F U d e high v j A B vo lab adj act bo bound
  have tp : 0 < (t:ℝ) := by linarith
  change 80/ε ≤ (t:ℝ)^(0.0001:ℝ) at large
  have small := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp large)
    (rpow_nonneg tp.le 0.9999)
  rw [mul_right_comm _ ε,← rpow_add tp,show (0.0001:ℝ)+0.9999=1 by norm_num,rpow_one] at small
  have pos : 0 < p.θ := rpow_pos_of_pos tp _
  have b := common_demand e (room ht) pos vo lab adj act bo
  have live : v ∈ d.live := mem_union_left _ vo
  linarith only [b,high,bound,e.vertex_loss live,e.vertex_loss (mem_union_right _ (e.active lab)),
    e.marks_bound live,small,one_le_rpow ht.le (by norm_num : (0:ℝ) ≤ 0.9999),
    rpow_le_rpow_of_exponent_le ht.le (by norm_num : (0.03521:ℝ) ≤ 0.9999)]

theorem eventual_common (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
      (1+ε/2)*t < value p d → ∀ {v j : ℕ} {A B : Names},
      v ∈ d.O → j ∈ d.A → d.G.Adj v j → (∀ i ∈ d.A, d.G.Adj v i → i ∈ A) →
      B ⊆ d.O → (A.card:ℝ) + B.card / p.L ≤ t + ε*t/8 →
      ε*t/4 ≤ (commonOutside d v j B).card :=
  eventual_common_of_rates hd hs he (WeightRates.fixed hd he)

end
end AHC.State.Sample
