import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.BaseDomain
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
namespace BaseDomain

theorem witness (base : BaseDomain p d z δ L C B κ)
    (hd : 0 < δ) (hs : δ ≤ 1/100) (rate : p.L - 1 = 1 + δ)
    (space : SamplingSpace p U z) (ext : Extremal p F U d) (test : TestBounds p (z^120) z)
    (room : Room p) (reg : ∀ V ⊆ d.O, ((d.O \ V).card:ℝ) ≤ z^994 →
      Region d V (z^940) ∧ ∀ i ∈ d.A, z^940 ≤ ((hood d.G V i).card:ℝ))
    (E : Names) (le : (E.card:ℝ) ≤ z^620) :
    ∃ S ⊆ C \ E, Sampled d p.q (z^120) S ∧ Joined d.G S ∧
      Path.Meets L ↑d.A S ∧ S.card ≤ ⌈6/δ⌉₊ := by
  have cost : C \ (C \ E) ⊆ E := by
    intro v m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    exact by_contra fun n => b (mem_sdiff.mpr ⟨a,n⟩)
  have thin := base.loss space.large ((Nat.cast_le.mpr (card_le_card cost)).trans le)
  obtain ⟨r,large⟩ := reg _ (sdiff_subset.trans base.rules.sub) (thin.trans
    (power_gap space.large (by decide : 993 < 994) (by norm_num : (2:ℝ) ≤ 3000)))
  have rules := base.rules.restrict (sdiff_subset : C \ E ⊆ C)
  have pat := base.pat.restrict (sdiff_subset : C \ E ⊆ C)
  obtain ⟨T,m,s,j,a⟩ := Shapes.meet space ext rules (B:=B) pat.active base.count r large
  have gr := rules.rep_growth test ext room (by linarith only [rate,hd]) s m pat.active
    (fun i b x u => base.safe i b x (mem_sdiff.mp u).1)
  rw [rate] at gr
  exact pat.shorten hd hs m s j gr a

open Filter

theorem choose_path_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C B : Names} {κ : ℕ → Names},
    BaseDomain p d z δ L C B κ →
    ∃ A D P f n, Domains p d z δ L A D B κ ∧ P ⊆ A ∧
      FirstPath d p.q (z^120) L P f n (rounded p d) (1+δ) ∧
      MinimumOrder d p.q (z^120) L D P ∧
      ((D.image κ).card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)) := by
  have hδ : δ ≤ 0.01 := by linarith only [hs]
  filter_upwards [domain_region_of_rates hd hs he rates₀,Shapes.cost_of_rates hd hs rates₀,rates₀.room hd hδ,
    rates₀.big] with t reg cost room big
  intro ht p z F U d ext sz high L C B κ base
  obtain ⟨nr,rho,rank,un,_,u⟩ := scale_budget hd hδ ht big sz
  have space : SamplingSpace p U z := ⟨big,nr,rho,rank,un⟩
  have test := test_bounds hd ht big u
  have rate : p.L - 1 = 1 + δ := by change 2+δ-1=1+δ; ring
  have get := base.witness hd hs rate space ext test (room ht) (reg ht ext sz high)
  obtain ⟨A,D,P,ad,dc,loss,many,pa,s,j,h,b,mn⟩ := Shapes.select p d L
    (by linarith only [big] : 0 ≤ z) (cost ht _ base.classes)
    (fun v m => mem_image_of_mem κ m) get
  have dom := base.domains big ad dc loss many
  obtain ⟨f,n,line⟩ := dom.first space ext test (room ht) rate hd pa s j h b mn
  exact ⟨A,D,P,f,n,dom,pa,line,mn,
    (Nat.cast_le.mpr (card_le_card (image_subset_image dc))).trans base.classes⟩

theorem choose_path {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C B : Names} {κ : ℕ → Names},
    BaseDomain p d z δ L C B κ →
    ∃ A D P f n, Domains p d z δ L A D B κ ∧ P ⊆ A ∧
      FirstPath d p.q (z^120) L P f n (rounded p d) (1+δ) ∧
      MinimumOrder d p.q (z^120) L D P ∧
      ((D.image κ).card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)) :=
  choose_path_of_rates hd hs he (WeightRates.fixed hd he)

end BaseDomain
end
end AHC.State.Sample
