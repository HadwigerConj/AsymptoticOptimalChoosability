import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.PriceLightest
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

open Filter

theorem no_comparable_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {κ : ℕ → Names} {B : Names},
    Classes.Index p d z L C κ → Thick d C κ z → J ⊆ ↑B → (B.card:ℝ) ≤ z^21 →
    ((d.O \ C).card:ℝ) ≤ z^994 → c.Comparable c' → False := by
  filter_upwards [no_candidates_of_rates hd hs he rates₀,control_of_rates hd hs rates₀,rates₀.pattern,
    rates₀.eight] with t stop ctrl few big
  intro ht p z F U d ext sz high L C J G cost c c' κ B ix th rep count thin h
  have a := ctrl ht ext sz c
  have b := ctrl ht ext sz c'
  obtain ⟨T,sub,many,size,low,order⟩ := c.initial_segment a ix th few
  refine stop ht ext sz high c c' ix rep count thin h.same (c.remain c' a h few sub many) ?_
  intro v m
  obtain ⟨k,k'⟩ := mem_inter.mp m
  refine ⟨⟨c.mem_family.mp (sub k),low _ k⟩,⟨c'.mem_family.mp k',by rw [h.weight]; exact low _ k⟩,
    (c.segment_price c' a b h few sub size order k).trans (add_le_add le_rfl ?_)⟩
  have pow : z^999*z = (t:ℝ) := by
    unfold z
    rw [← pow_succ,scale_pow ht]
    norm_num
  have nz : 0 < z := (div_pos (by norm_num) he).trans_le big
  have g := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp big) (by positivity : 0 ≤ z^999)
  change z^999 * 8 ≤ z^999 * (z*ε) at g
  rw [← mul_assoc,pow] at g
  linarith only [g]

theorem no_comparable {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c c' : ReturnCopy p d z δ L C J G cost) {κ : ℕ → Names} {B : Names},
    Classes.Index p d z L C κ → Thick d C κ z → J ⊆ ↑B → (B.card:ℝ) ≤ z^21 →
    ((d.O \ C).card:ℝ) ≤ z^994 → c.Comparable c' → False :=
  no_comparable_of_rates hd hs he (WeightRates.fixed hd he)

end ReturnCopy
end
end AHC.State.Sample
