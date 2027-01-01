import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.ExcludeReplica
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



open Filter

/-- The contradiction from the missed label, the partition and the
preselected contacts of Section 6, including the argument with both copies. -/
theorem Domains.no_prepared_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C D B P A Y W H M N : Names} {κ : ℕ → Names}
      {pieces : Finset Names} {f : ℕ → ℕ} {n i : ℕ},
    Domains p d z δ L C D B κ → P ⊆ C →
    FirstPath d p.q (z^120) L P f n (rounded p d) (1+δ) →
    MinimumOrder d p.q (z^120) L D P →
    EndPartition p d z L C P A Y W H M pieces f n →
    ((profile d L (f n)).card:ℝ) + Y.card / p.L ≤ t + ε*t/8 →
    PreparedEnd d p.q (z^120) L C P N (f n) pieces ⌈7/δ^2⌉₊ →
    i ∈ misses d P → PrivateAt L P (f n) i →
    (∀ R ∈ pieces, z^945 ≤ (hood d.G R (f n)).card → ∀ v ∈ R, ¬L i v) → False := by
  filter_upwards [beyond_end_of_rates hd hs he rates₀,Domains.exclude_of_rates hd hs he rates₀,
    rates₀.both,rates₀.big,
    rates₀.room hd (by linarith only [hs])] with t beyond stop many big room
  intro ht p z F U d ext sz high L C D B P A Y W H M N κ pieces f n i h pc a mn part bd pre m pr no
  have path := h.path (by change 2+δ-1=1+δ; ring) hd hs pc a mn
  have minC : MinimumOrder d p.q (z^120) L C P := fun T sub => mn T (sub.trans h.sub)
  have mates := (h.ix.restrict h.sub).mates h.small (by linarith only [big])
  have b := beyond ht ext sz high path minC mates part bd pre m pr no
  have cap := a.capacity hd hs
  have pk : P.card ≤ ⌈6/δ⌉₊ := (Nat.le_add_right _ _).trans cap
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.add_le_add_right (pk.trans (Nat.le_add_right _ ⌈6/δ⌉₊)) 3)).trans many
  obtain ⟨nr,rho,rank,un,_,u⟩ := scale_budget hd (by linarith only [hs]) ht big sz
  have space : EndSpace p d z δ L C P ↑B ⌈6/δ⌉₊ f n :=
    ⟨path,cap,few,test_bounds hd ht big u,room ht,F,U,⟨big,nr,rho,rank,un⟩,ext⟩
  obtain ⟨_,_,c,e,_⟩ := b.initial space part minC hs mates
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right _ 3)).trans many)
  exact stop ht ext sz high h c (by rw [e]; exact mn)

theorem Domains.no_prepared {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C D B P A Y W H M N : Names} {κ : ℕ → Names}
      {pieces : Finset Names} {f : ℕ → ℕ} {n i : ℕ},
    Domains p d z δ L C D B κ → P ⊆ C →
    FirstPath d p.q (z^120) L P f n (rounded p d) (1+δ) →
    MinimumOrder d p.q (z^120) L D P →
    EndPartition p d z L C P A Y W H M pieces f n →
    ((profile d L (f n)).card:ℝ) + Y.card / p.L ≤ t + ε*t/8 →
    PreparedEnd d p.q (z^120) L C P N (f n) pieces ⌈7/δ^2⌉₊ →
    i ∈ misses d P → PrivateAt L P (f n) i →
    (∀ R ∈ pieces, z^945 ≤ (hood d.G R (f n)).card → ∀ v ∈ R, ¬L i v) → False :=
  Domains.no_prepared_of_rates hd hs he (WeightRates.fixed hd he)

end
end AHC.State.Sample
