import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.ShortReachedList
import AsymptoticHadwiger.FewPieces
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

open Filter
variable {ε : ℝ}

theorem FirstPath.capacity (path : FirstPath d p.q y L P f n (rounded p d) (1+δ))
    (hd : 0 < δ) (hs : δ ≤ 1/100) : P.card+2 ≤ ⌈6/δ⌉₊ := by
  have b := path.small
  rw [show (1:ℝ)+δ-1 = δ by ring,lt_div_iff₀ hd] at b
  apply Nat.cast_le.mp (le_trans _ (Nat.le_ceil (6/δ)))
  push_cast
  rw [le_div_iff₀ hd]
  linarith only [b,hs]

set_option maxRecDepth 4096 in
/-- Starting with the end from Lemma 13, the retained families and a
bound on their demand, apply Lemma 14 and the ordering argument. -/
theorem beyond_end_of_rates (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C P A Y W H M N : Names} {pieces : Finset Names}
      {J : Set ℕ} {f : ℕ → ℕ} {n i : ℕ},
    LightSetup p d (z^120) δ L C P J ⌈6/δ⌉₊ f n →
    MinimumOrder d p.q (z^120) L C P → MateSupply p d L C z →
    EndPartition p d z L C P A Y W H M pieces f n →
    ((profile d L (f n)).card:ℝ) + Y.card / p.L ≤ t + ε*t/8 →
    PreparedEnd d p.q (z^120) L C P N (f n) pieces ⌈7/δ^2⌉₊ →
    i ∈ misses d P → PrivateAt L P (f n) i →
    (∀ R ∈ pieces, z^945 ≤ (hood d.G R (f n)).card → ∀ v ∈ R, ¬L i v) →
    BeyondEnd p d z δ L C P A W J ⌈6/δ⌉₊ f n pieces := by
  have hδ : δ ≤ 0.01 := by linarith only [hs]
  filter_upwards [rates₀.big,rates₀.before,
    Boundary.separator_of_rates δ hd hδ he rates₀,order_tests_of_rates hd hs rates₀,eventual_supply_of_rates hd hs he rates₀,
    insertion_margin_of_rates he rates₀] with t big size sep tests supply margin
  intro ht p z F U d e ub high L C P A Y W H M N pieces J f n i l mn mates m bound pre miss pr no
  obtain ⟨nr,rho,rank,un,_⟩ := scale_budget hd hδ ht big ub
  have space : SamplingSpace p U z := ⟨big,nr,rho,rank,un⟩
  have cut := (sep ht F U d ub e high).1
  have ord := tests ht e ub
  rw [show (t:ℝ)^(0.12:ℝ) = z^120 by unfold z; rw [scale_pow ht]; norm_num] at ord
  have cap := l.first.capacity hd hs
  have pk : P.card ≤ ⌈6/δ⌉₊ := (Nat.le_add_right _ _).trans cap
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.add_le_add_right (Nat.add_le_add_right pk 3) (2*⌈7/δ^2⌉₊))).trans size
  have s : EndSpace p d z δ L C P J ⌈6/δ⌉₊ f n :=
    ⟨l,cap,(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right _ _)).trans few,
      ord.bounds,ord.room,F,U,space,e⟩
  have ins := supply ht e high l.rules (l.sub (l.first.line.inside n le_rfl))
    (m.subRight.trans l.rules.sub) bound
  have len := m.short_list hd ht rfl rfl space e cut s pre miss pr no
  apply m.bad_piece hd ht rfl rfl space e cut ord s mn mates
    (fun j a c => margin.trans (ins j a c)) pre miss pr len.le _ few
  rintro T m ⟨v,h,t⟩
  exact no T (mem_filter.mp m).1 (mem_filter.mp m).2.1 v h t

theorem beyond_end (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C P A Y W H M N : Names} {pieces : Finset Names}
      {J : Set ℕ} {f : ℕ → ℕ} {n i : ℕ},
    LightSetup p d (z^120) δ L C P J ⌈6/δ⌉₊ f n →
    MinimumOrder d p.q (z^120) L C P → MateSupply p d L C z →
    EndPartition p d z L C P A Y W H M pieces f n →
    ((profile d L (f n)).card:ℝ) + Y.card / p.L ≤ t + ε*t/8 →
    PreparedEnd d p.q (z^120) L C P N (f n) pieces ⌈7/δ^2⌉₊ →
    i ∈ misses d P → PrivateAt L P (f n) i →
    (∀ R ∈ pieces, z^945 ≤ (hood d.G R (f n)).card → ∀ v ∈ R, ¬L i v) →
    BeyondEnd p d z δ L C P A W J ⌈6/δ⌉₊ f n pieces :=
  beyond_end_of_rates hd hs he (WeightRates.fixed hd he)

end
end AHC.State.Sample
