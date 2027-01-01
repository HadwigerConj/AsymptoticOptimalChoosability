import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.WeightAtEnd
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}
structure Frame (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop) (C D B P : Names)
    (κ : ℕ → Names) (f : ℕ → ℕ) (n : ℕ) : Prop where
  dom : Domains p d z δ L C D B κ
  space : EndSpace p d z δ L C P ↑B ⌈6/δ⌉₊ f n
  min : MinimumOrder d p.q (z^120) L D P
  low : Lightest p d (z^120) L C P
  count : ((D.image κ).card:ℝ) ≤ (p.t:ℝ)^(8*(δ^2/25))

namespace Frame


open Filter

theorem choose_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∃ κ C D B P f n, Frame p d z δ (classProfile d κ) C D B P κ f n := by
  have hδ : δ ≤ 0.01 := by linarith only [hs]
  filter_upwards [minimum_path_of_rates hd hs he rates₀,rates₀.big,rates₀.oneMore,
    rates₀.room hd hδ] with t path big few room
  intro ht p z F U d ext sz high
  obtain ⟨κ,B,C,D,P,f,n,dom,sub,a,mn,count⟩ := path ht ext sz high
  obtain ⟨nr,rho,rank,un,_,u⟩ := scale_budget hd hδ ht big sz
  have space : SamplingSpace p U z := ⟨big,nr,rho,rank,un⟩
  have test := test_bounds hd ht big u
  have rate : p.L - 1 = 1 + δ := by change 2+δ-1=1+δ; ring
  obtain ⟨T,g,m,tc,l,b,low⟩ := dom.lightest space ext test (room ht) rate hd hs sub a mn
  have cap := l.capacity hd hs
  have lim := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.add_le_add_right cap 1)).trans few
  exact ⟨κ,C,D,B,T,g,m,dom,⟨dom.path rate hd hs tc l b,cap,lim,test,room ht,F,U,space,ext⟩,
    b,low,count⟩

theorem choose {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let z := scale t
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∃ κ C D B P f n, Frame p d z δ (classProfile d κ) C D B P κ f n :=
  choose_of_rates hd hs he (WeightRates.fixed hd he)

variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem path : FirstPath d p.q (z^120) L P f n (rounded p d) (1+δ) := r.space.setup.first

theorem mates : MateSupply p d L C z := by
  obtain ⟨_,_,sp,_⟩ := r.space.space
  exact (r.dom.ix.restrict r.dom.sub).mates r.dom.small (by linarith only [sp.large])

theorem reverse : Frame p d z δ L C D B P κ (reversePath f n) n :=
  ⟨r.dom,⟨{r.space.setup with first := r.path.reverse},r.space.size,r.space.few,
    r.space.tests,r.space.room,r.space.space⟩,r.min,r.low,r.count⟩

theorem odds : parity (reversePath f n) n 1 = parity f n 1 := by
  have l := r.path
  have e := even_length (l.line.number l.growth l.len l.left l.right).toHyp
  change n%2 = 0 at e
  ext x
  rw [in_parity,in_parity]
  constructor
  · rintro ⟨i,b,a,rfl⟩
    exact ⟨n-i,by omega,by omega,rfl⟩
  rintro ⟨i,b,a,rfl⟩
  exact ⟨n-i,by omega,by omega,by rw [reversePath,Nat.sub_sub_self b]⟩

end Frame
end
end AHC.State.Sample
