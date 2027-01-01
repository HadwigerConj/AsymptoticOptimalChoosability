import AsymptoticHadwiger.ConstructEndPartition
import AsymptoticHadwiger.ExcludePrepared
import AsymptoticHadwiger.StateReduction
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



open Filter

/-- The extremal-state estimate in Section 2. -/
theorem extremal_bound_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε)
    {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ), let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
      (U.card : ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d → value p d ≤ (1+ε)*t := by
  have hs' : δ ≤ 1/100 := by linarith only [hs]
  filter_upwards [Frame.selected_of_rates hd hs' he rates₀,Domains.no_prepared_of_rates hd hs' he rates₀,
    rates₀.big,rates₀.eight] with t select stop big many
  intro ht p F U d sz ext
  let z := scale t
  by_contra! fail
  have high : (1+ε/2)*t < value p d := by
    linarith only [fail,mul_pos he (zero_lt_one.trans ht)]
  obtain ⟨κ,C,D,B,P,f,n,Z,pieces,N,i,a⟩ := select ht ext sz high
  obtain ⟨_,_,_,_,lim,_⟩ := scale_budget hd hs ht big sz
  obtain ⟨A,Y,W,H,M,part,bd⟩ := a.frame.end_partition a.parts lim
  refine stop ht ext sz high a.frame.dom a.frame.space.setup.sub a.frame.path a.frame.min
    part (bd.trans (add_le_add le_rfl ?_)) a.pre a.miss a.privateEnd a.absent
  have pow : z^999*z = (t:ℝ) := by
    unfold z
    rw [← pow_succ,scale_pow ht]
    norm_num
  have one : 1 ≤ z := by linarith only [big]
  have g := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp many) (by positivity : 0 ≤ z^999)
  change z^999 * 8 ≤ z^999 * (z*ε) at g
  rw [← mul_assoc,pow] at g
  exact (pow_le_pow_right₀ one (by decide : 950 ≤ 999)).trans (by linarith only [g])

theorem extremal_bound : ExtremalBound := by
  intro δ hd hs ε he
  exact extremal_bound_of_rates hd hs he (WeightRates.fixed hd he)

end
end AHC.State.Sample
