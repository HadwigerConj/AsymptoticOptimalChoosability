import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.SurvivingNeighbour
import AsymptoticHadwiger.ProfileRules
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

def profile (d : Data) (L : ℕ → ℕ → Prop) (v : ℕ) := d.A.filter fun i => L i v

def InsertionSupply (d : Data) (v : ℕ) (B : Names) (a : ℝ) :=
  ∀ i ∈ d.A, d.G.Adj v i → a ≤ (commonOutside d v i B).card

open Filter in
theorem eventual_supply_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
      (1+ε/2)*t < value p d → ∀ {y : ℝ} {L : ℕ → ℕ → Prop} {C B : Names} {v : ℕ},
      ProfileRules p d y C L → v ∈ C → B ⊆ d.O →
      ((profile d L v).card:ℝ) + B.card / p.L ≤ t + ε*t/8 →
      InsertionSupply d v B (ε*t/4) := by
  filter_upwards [eventual_common_of_rates hd hs he rates₀] with t h
  intro ht p F U d e high y L C B v prof m sub bound i lab adj
  exact h ht e high (prof.sub m) lab adj
    (fun l active a => mem_filter.mpr ⟨active,prof.sees v m l active a⟩) sub bound

open Filter in
theorem eventual_supply (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
      (1+ε/2)*t < value p d → ∀ {y : ℝ} {L : ℕ → ℕ → Prop} {C B : Names} {v : ℕ},
      ProfileRules p d y C L → v ∈ C → B ⊆ d.O →
      ((profile d L v).card:ℝ) + B.card / p.L ≤ t + ε*t/8 →
      InsertionSupply d v B (ε*t/4) :=
  eventual_supply_of_rates hd hs he (WeightRates.fixed hd he)

def CanInsert (p : Params) (d : Data) (z : ℝ) (v : ℕ)
    (B N loss : Names) (pieces : Finset Names) : Prop :=
  ∀ i ∈ d.A, d.G.Adj v i →
    ∃ x ∈ d.O, d.G.Adj v x ∧ d.G.Adj x i ∧ x ∉ B ∧ x ∉ N ∧ x ∉ loss ∧
      Sampled d p.q (z^120) (insert x N) ∧
      ∀ R ∈ pieces, x ∈ R → z^945 ≤ (hood d.G R v).card

theorem InsertionSupply.survive (s : InsertionSupply d v B a)
    (space : SamplingSpace p U z) (e : Extremal p F U d)
    (init : Sampled d p.q (z^120) N) (few : (2:ℝ)^(N.card+2) ≤ z)
    (small : (N.card:ℝ) + loss.card + z^400 + pieces.card * z^945 < a) :
    CanInsert p d z v B N loss pieces := fun i m t =>
  surviving_neighbour space e init few (small.trans_le (s i m t))

end
end AHC.State.Sample
