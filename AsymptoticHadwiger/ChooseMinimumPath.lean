import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.ChooseDomain
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



open Filter

/-- Starting with an extremal state above the target value, choose
the classes, representatives, two domains and the initial minimum path. -/
theorem minimum_path_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∃ (κ : ℕ → Names) (B C D P : Names) (f : ℕ → ℕ) (n : ℕ),
      Domains p d z δ (classProfile d κ) C D B κ ∧ P ⊆ C ∧
      FirstPath d p.q (z^120) (classProfile d κ) P f n (rounded p d) (1+δ) ∧
      MinimumOrder d p.q (z^120) (classProfile d κ) D P ∧
      ((D.image κ).card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)) := by
  have hδ : δ ≤ 0.01 := by linarith only [hs]
  filter_upwards [Classes.supply_of_rates hd hs rates₀,rates₀.big,Shapes.cost_of_rates hd hs rates₀,rates₀.room hd hδ,
    BaseDomain.choose_path_of_rates hd hs he rates₀] with t supply big bound room path
  intro ht p z F U d ext sz high
  obtain ⟨X,κ,a⟩ := supply ht ext sz
  obtain ⟨nr,rho,rank,un,_,u⟩ := scale_budget hd hδ ht big sz
  have space : SamplingSpace p U z := ⟨big,nr,rho,rank,un⟩
  obtain ⟨B,pat,count⟩ := Classes.choose_patterns (d:=d) big (bound ht _ a.count)
  obtain ⟨V,base⟩ := a.domain space ext (test_bounds hd ht big u) (room ht)
    (Classes.class_count hs hd ht) pat count
  exact ⟨κ,B,path ht ext sz high base⟩

theorem minimum_path {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∃ (κ : ℕ → Names) (B C D P : Names) (f : ℕ → ℕ) (n : ℕ),
      Domains p d z δ (classProfile d κ) C D B κ ∧ P ⊆ C ∧
      FirstPath d p.q (z^120) (classProfile d κ) P f n (rounded p d) (1+δ) ∧
      MinimumOrder d p.q (z^120) (classProfile d κ) D P ∧
      ((D.image κ).card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)) :=
  minimum_path_of_rates hd hs he (WeightRates.fixed hd he)

end
end AHC.State.Sample
