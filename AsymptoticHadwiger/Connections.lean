import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.LightPath
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}


open Filter

/-- Lemma 19 in the enlarged domain. The configuration was fixed before
Lemma 18. The two mates are chosen after the additional vertex x. The
weights need not be divided by the weight of the last end. -/
theorem connections_of_rates (hd : 0 < δ) (hs : δ ≤ 0.01) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W S : Names} {J : Set ℕ} {f : ℕ → ℕ}
      {n i j u : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ},
    Designations p d y δ L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    (∀ T ⊆ C, Sampled d p.q y T → Joined d.G T → Path.Meets L ↑d.A T → P.card ≤ T.card) →
    S.card + 2 ≤ ⌈6/δ⌉₊ → (∃ c, Proper d.G (insert (f n) W) c) →
    ∀ {v x : ℕ}, Substitute p d y L C S (f 0) v → rounded p d v ≤ rounded p d (f 0) →
    Additional p d y C S x → Sampled d p.q y (insert v (insert x S)) →
    (∃ u₁ u₂, EndMates p d y L C P (f 0) (f n) x u₁ u₂) →
    ((¬Substitute p d y L C S (f 0) x) →
      (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ L l x) →
      LightPath p d y δ L C S v x (f n) → ∀ t ∈ S.erase (f 0), ¬d.G.Adj t x) ∧
    (d.G.Adj x v →
      (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ ¬L l x) →
      (∀ t ∈ W, ¬d.G.Adj t x) ∧ (∀ k, k ≤ n → d.G.Adj (f k) x → k ≤ 2) ∧
      (d.G.Adj x j → d.G.Adj x (f n))) := by
  filter_upwards [rates₀.big,rates₀.room hd hs,route_of_rates hd hs rates₀,connections_ii_of_rates hd hs rates₀]
    with t big room rt second
  intro ht p y F U d vld small L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g s
    mn size col v x member low extra pair mates
  refine ⟨?_,second ht vld small s mn size member low extra pair⟩
  rintro outside ⟨l,priv,miss,seen⟩ path
  obtain ⟨c,col⟩ := col
  obtain ⟨u₁,u₂,mates⟩ := mates
  have sz := (scale_budget hd hs ht big small).2.2.2.2.2
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have test : TestBounds p y (scale t) := by rw [ey]; exact test_bounds hd ht big sz
  have app (v l : ℕ) (h : RouteData p d y L C P W J f n j v i l) :=
    (rt ht vld small s.setup h).2.2
  exact s.light_connection test vld (room ht) (by linarith only [hs])
    app size col member low extra outside mates priv seen miss pair path

theorem connections (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W S : Names} {J : Set ℕ} {f : ℕ → ℕ}
      {n i j u : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ},
    Designations p d y δ L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    (∀ T ⊆ C, Sampled d p.q y T → Joined d.G T → Path.Meets L ↑d.A T → P.card ≤ T.card) →
    S.card + 2 ≤ ⌈6/δ⌉₊ → (∃ c, Proper d.G (insert (f n) W) c) →
    ∀ {v x : ℕ}, Substitute p d y L C S (f 0) v → rounded p d v ≤ rounded p d (f 0) →
    Additional p d y C S x → Sampled d p.q y (insert v (insert x S)) →
    (∃ u₁ u₂, EndMates p d y L C P (f 0) (f n) x u₁ u₂) →
    ((¬Substitute p d y L C S (f 0) x) →
      (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ L l x) →
      LightPath p d y δ L C S v x (f n) → ∀ t ∈ S.erase (f 0), ¬d.G.Adj t x) ∧
    (d.G.Adj x v →
      (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ ¬L l x) →
      (∀ t ∈ W, ¬d.G.Adj t x) ∧ (∀ k, k ≤ n → d.G.Adj (f k) x → k ≤ 2) ∧
      (d.G.Adj x j → d.G.Adj x (f n))) :=
  connections_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))
end
end AHC.State.Sample
