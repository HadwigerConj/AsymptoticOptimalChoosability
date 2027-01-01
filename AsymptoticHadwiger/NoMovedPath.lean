import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.SelectSecond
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
variable {loss : Names} {pieces : Finset Names} {ε : ℝ}

open Filter

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Lemmas 21 and 22 and insertion at the moved endpoint. -/
theorem no_movable_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c : ReturnCopy p d z δ L C J G cost) {w : ℕ} {loss B : Names} {pieces : Finset Names},
    c.Partition w loss pieces → c.movable B w (t+ε*t/8) → False := by
  have hδ : δ ≤ 0.01 := by linarith only [hs]
  filter_upwards [ready_of_rates hd hs rates₀,miss_new_of_rates hd hδ rates₀,few_new_of_rates hd hδ he rates₀,
    eventual_supply_of_rates hd hs he rates₀,insertion_margin_of_rates he rates₀,rates₀.pattern,
    rates₀.second] with t rd miss few supply margin small many
  intro ht p z F U d ext sz high L C J G cost c w loss B pieces part mov
  have r := rd ht ext sz c
  obtain ⟨v,m,sel⟩ := select hd hs ht many c r part mov
  obtain ⟨a,u,price⟩ := mov.2 v m
  obtain ⟨⟨mv⟩,joint⟩ := c.move r a u
  have ey : (t:ℝ)^(0.12:ℝ) = z^120 := by unfold z; rw [scale_pow ht]; norm_num
  have ea : (t:ℝ)^(0.945:ℝ) = z^945 := by unfold z; rw [scale_pow ht]; norm_num
  have el : (t:ℝ)^(0.995:ℝ) = z^995 := by unfold z; rw [scale_pow ht]; norm_num
  dsimp only at miss few
  rw [ey,ea] at miss few
  rw [el] at few
  have s := c.config
  have width : c.S.card + 2 ≤ ⌈6/δ⌉₊ :=
    (Nat.add_le_add_left (by decide : 2 ≤ 3) _).trans c.width
  have base := insert_subset_insert v (subset_insert w c.S)
  have sample := u.2.2.2.1
  obtain ⟨f,g,space,e⟩ := c.space.space
  have number := (Nat.cast_le.mpr part.count).trans
    (scale_budget hd hδ ht space.large sz).2.2.2.2.1
  refine c.reached part r a u sel ?_ ?_ ?_
  · exact miss ht ext sz s mv a.1 a.2 joint part.count part.regions part.freq part.part.inside
  · exact few ht ext sz high s c.minimum width c.col a.1 a.2
      (s.heavier_end c.pair.growth).le (c.candidate_height r a u)
      (fun t m => (c.heavy _ (mem_erase.mp m).2).le)
      (fun _ ad _ => c.mates ad) (c.enlarge part) part.keep part.small sample base
      (c.capacity v w).1 part.count part.regions part.freq part.thick
  exact (supply ht ext high s.setup.rules a.1.1.inside c.family_sub price).available
    space e sample ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (c.capacity v w).2).trans small) part.small number margin

theorem no_movable (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C : Names} {J : Set ℕ} {G cost : ℝ}
      (c : ReturnCopy p d z δ L C J G cost) {w : ℕ} {loss B : Names} {pieces : Finset Names},
    c.Partition w loss pieces → c.movable B w (t+ε*t/8) → False :=
  no_movable_of_rates hd hs he (WeightRates.fixed hd he)

end ReturnCopy
end
end AHC.State.Sample
