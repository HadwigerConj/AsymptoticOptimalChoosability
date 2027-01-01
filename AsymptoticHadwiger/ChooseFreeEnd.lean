import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.OrientedMiss
import AsymptoticHadwiger.MissEnd
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}
namespace Frame

open Filter

/-- Lemma 13 with the choices of the two domains, the path,
the partition, the prescriptions and both endpoints included. -/
theorem selected_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∃ κ C D B P f n Z pieces N i,
      Selected p d z δ (classProfile d κ) C D B P κ f n Z pieces N i := by
  have hδ : δ ≤ 0.01 := by linarith only [hs]
  filter_upwards [choose_of_rates hd hs he rates₀,miss_end_of_rates hd hδ rates₀,rates₀.big,
    rates₀.first] with t path last big many
  intro ht p z F U d ext sz high
  obtain ⟨κ,C,D,B,P,f,n,r⟩ := path ht ext sz high
  obtain ⟨_,_,_,_,lim,inv⟩ := scale_budget hd hδ ht big sz
  obtain ⟨Z,pieces,part⟩ := r.partition lim inv
  obtain ⟨T,g,free,N,s,o,fixed,pre⟩ := r.preselect hd hs ht part.count many
  rw [← o] at part
  have off (W) (m : W ∈ pieces) (u) (a : u ∈ parity g n 1) (v) (b : v ∈ W) :
      ¬d.G.Adj u v := fun e => (mem_filter.mp (part.sub _ m b)).2 (.inr ⟨u,a,e⟩)
  have ey : (t:ℝ)^(0.12:ℝ) = z^120 := by unfold z; rw [scale_pow ht]; norm_num
  have ea : (t:ℝ)^(0.945:ℝ) = z^945 := by unfold z; rw [scale_pow ht]; norm_num
  have eb : (t:ℝ)^(0.4:ℝ) = z^400 := by unfold z; rw [scale_pow ht]; norm_num
  dsimp only at last
  rw [ey,ea,eb] at last
  obtain ⟨u,e,k,i,m,l,h,a⟩ := last ht ext sz s.path fixed part.count part.regions off part.freq
    (fun W b i _ x v => s.space.setup.rules.actual _ (mem_filter.mp (part.sub W b v)).1 i)
  obtain ⟨j,q⟩ := s.orient part e (pre _ e k) m ⟨l,h⟩ a
  exact ⟨κ,C,D,B,T,j,n,Z,pieces,N,i,q⟩

theorem selected {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∃ κ C D B P f n Z pieces N i,
      Selected p d z δ (classProfile d κ) C D B P κ f n Z pieces N i :=
  selected_of_rates hd hs he (WeightRates.fixed hd he)

end Frame
end
end AHC.State.Sample
