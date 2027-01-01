import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.UsablePieces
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

variable {loss : Names} {ε : ℝ}

open Filter Real in
theorem insertion_margin_of_rates (he : 0 < ε) {δ : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, scale t^996 ≤ ε*t/4 := by
  filter_upwards [rates₀.insert, rates₀.large]
    with t large lt
  have ht : 1 < (t:ℝ) := by exact_mod_cast lt
  have pos : 0 < (t:ℝ) := by linarith
  change 4/ε ≤ (t:ℝ)^(0.004:ℝ) at large
  have m := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp large)
    (rpow_nonneg pos.le 0.996)
  rw [mul_right_comm _ ε,← rpow_add pos,show (0.004:ℝ)+0.996=1 by norm_num,rpow_one] at m
  rw [scale_pow ht]
  norm_num
  linarith only [m]

open Filter Real in
theorem insertion_margin (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, scale t^996 ≤ ε*t/4 :=
  insertion_margin_of_rates he (WeightRates.fixed (show (0:ℝ) < 1 by norm_num) he)

set_option maxRecDepth 4096 in
theorem InsertionSupply.available (s : InsertionSupply d v B a)
    (space : SamplingSpace p U z) (e : Extremal p F U d)
    (init : Sampled d p.q (z^120) N) (few : (2:ℝ)^(N.card+2) ≤ z)
    (small : (loss.card:ℝ) ≤ z^995) (number : (pieces.card:ℝ) ≤ z^2)
    (margin : z^996 ≤ a) : CanInsert p d z v B N loss pieces := by
  have one : 1 < z := by linarith only [space.large]
  have pos := zero_lt_one.trans one
  have h : (N.card:ℝ) < 2^N.card := by exact_mod_cast Nat.lt_two_pow_self (n:=N.card)
  have n := h.trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_add_right N.card 2)).trans few)
  have c := mul_le_mul_of_nonneg_right number (by positivity : 0 ≤ z^945)
  rw [← pow_add] at c
  apply s.survive space e init few
  apply lt_of_lt_of_le _ margin
  linarith only [n,c,small,power_gap space.large (by decide : 1 < 995)
      (by norm_num : (1:ℝ) ≤ 3000),
    pow_le_pow_right₀ one.le (by decide : 400 ≤ 995),
    pow_le_pow_right₀ one.le (by decide : 2+945 ≤ 995),
    power_gap space.large (by decide : 995 < 996) (by norm_num : (4:ℝ) ≤ 3000)]

end
end AHC.State.Sample
