import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.NewCount
import AsymptoticHadwiger.SeparatorProof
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

/-- Lemma 22. N contains the fixed vertices of the old and moved
configurations. The size, weight and mate bounds precede the lemma.
No lower bound on weights in the pieces is assumed. -/
theorem few_new_of_rates {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    let a := (t:ℝ)^(0.945:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C P W S N loss : Names} {J' : Set ℕ} {f : ℕ → ℕ}
      {n i j u v : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ} {pieces : Finset Names},
    Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    (∀ T ⊆ C, Sampled d p.q y T → Joined d.G T → Path.Meets L ↑d.A T → P.card ≤ T.card) →
    S.card + 2 ≤ ⌈6/δ⌉₊ → (∃ c, Proper d.G (insert (f n) W) c) →
    Substitute p d y L C S (f 0) v → rounded p d v ≤ rounded p d (f 0) →
    rounded p d (f 0) ≤ rounded p d (f n) → rounded p d (f n)/2 < rounded p d v →
    (∀ t ∈ S.erase (f 0), δ*rounded p d (f n) ≤ rounded p d t) →
    (∀ x, Additional p d y C S x → Sampled d p.q y (insert v (insert x S)) →
      ∃ u₁ u₂, EndMates p d y L C P (f 0) (f n) x u₁ u₂) →
    MovedPieces p d y L C S N loss (f 0) pieces →
    f 1 ∉ loss → (loss.card:ℝ) ≤ (t:ℝ)^(0.995:ℝ) →
    Sampled d p.q y N → insert v S ⊆ N → N.card ≤ S.card+2 →
    pieces.card ≤ ⌈1/p.β⌉₊ →
    (∀ B ∈ pieces, Region d B a) →
    (∀ B ∈ pieces, ∀ l ∈ d.A, (contact L B l).Nonempty → a ≤ (contact L B l).card) →
    (∀ B ∈ pieces, ∀ x ∈ B, a ≤ ((B.filter fun u => rounded p d u = rounded p d x).card:ℝ)) →
    (reachedNew d.G L P W (f 0) v pieces a).card < ⌈19/δ^2⌉₊ := by
  filter_upwards [rates₀.big,rates₀.twoMore,rates₀.room hd hs,
    Boundary.separator_of_rates δ hd hs he rates₀,route_of_rates hd hs rates₀,connections_of_rates hd hs rates₀] with t big many room sep rt conn
  intro ht p y a F U d vld small valueHigh L C P W S N loss J' f n i j u v I₀ I₁ I₂ H₀ l₀ m₀ ω g
    pieces s mn size col member lighter order large high mates part keep total init base len number
    reg freq thick
  obtain ⟨nr,rho,rank,un,ln,sz⟩ := scale_budget hd hs ht big small
  have space : SamplingSpace p U (scale t) := ⟨big,nr,rho,rank,un⟩
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have ea : a = scale t^945 := by unfold a; rw [scale_pow ht]; norm_num
  have et : (t:ℝ)^(0.995:ℝ) = scale t^995 := by rw [scale_pow ht]; norm_num
  have test : TestBounds p y (scale t) := by rw [ey]; exact test_bounds hd ht big sz
  have app (x k : ℕ) (h : RouteData p d y L C P W J' f n j x i k) :=
    (rt ht vld small s.setup h).2.2
  have info (x) (b : Substitute p d y L C S (f 0) x) := s.info test vld (room ht) (app x) b
  have useConn (x) (e : Additional p d y C S x)
      (r : Sampled d p.q y (insert v (insert x S))) :
      ¬Substitute p d y L C S (f 0) x →
      (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ L l x) →
      LightPath p d y δ L C S v x (f n) → ∀ t ∈ S.erase (f 0), ¬d.G.Adj t x :=
    (conn ht vld small s mn size col member lighter e r (mates x e r)).1
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.add_le_add_right (len.trans size) 2)).trans many
  have cap : (2:ℝ)^⌈6/δ⌉₊ ≤ scale t :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right _ 2)).trans many
  rw [ey] at test info useConn part member s init
  rw [ea] at reg freq thick ⊢
  rw [et] at total
  have tp : 0 < (t:ℝ) := by linarith
  have qt : p.q = (scale t^30)⁻¹ := by
    change (t:ℝ)^(-(0.03:ℝ)) = _
    rw [rpow_neg tp.le,scale_pow ht]
    norm_num
  have th : p.θ = (scale t^5)⁻¹ := by
    change (t:ℝ)^(-(0.005:ℝ)) = _
    rw [rpow_neg tp.le,scale_pow ht]
    norm_num
  have maxCost : scale t^50 ≤ (t:ℝ)^(0.9:ℝ) := by
    rw [scale_pow ht]; exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)
  have budget : scale t^999 ≤ (t:ℝ)^(0.99998:ℝ) := by
    rw [scale_pow ht]; exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)
  obtain ⟨D,pairs,fees⟩ := s.substitute_tests space test vld (room ht) cap info qt th maxCost
    budget (space.omitted vld init few total (f 0))
  have pt : 0 < p.θ := rpow_pos_of_pos tp _
  exact s.new_count space test vld (room ht) hs (sep ht F U d small vld valueHigh).1 pt
    member large high (fun x h => (info x h).heavy) useConn part keep init base few fees pairs
    (info v member) lighter order cap ((Nat.cast_le.mpr number).trans ln) reg freq thick

theorem few_new {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    let a := (t:ℝ)^(0.945:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C P W S N loss : Names} {J' : Set ℕ} {f : ℕ → ℕ}
      {n i j u v : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ} {pieces : Finset Names},
    Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    (∀ T ⊆ C, Sampled d p.q y T → Joined d.G T → Path.Meets L ↑d.A T → P.card ≤ T.card) →
    S.card + 2 ≤ ⌈6/δ⌉₊ → (∃ c, Proper d.G (insert (f n) W) c) →
    Substitute p d y L C S (f 0) v → rounded p d v ≤ rounded p d (f 0) →
    rounded p d (f 0) ≤ rounded p d (f n) → rounded p d (f n)/2 < rounded p d v →
    (∀ t ∈ S.erase (f 0), δ*rounded p d (f n) ≤ rounded p d t) →
    (∀ x, Additional p d y C S x → Sampled d p.q y (insert v (insert x S)) →
      ∃ u₁ u₂, EndMates p d y L C P (f 0) (f n) x u₁ u₂) →
    MovedPieces p d y L C S N loss (f 0) pieces →
    f 1 ∉ loss → (loss.card:ℝ) ≤ (t:ℝ)^(0.995:ℝ) →
    Sampled d p.q y N → insert v S ⊆ N → N.card ≤ S.card+2 →
    pieces.card ≤ ⌈1/p.β⌉₊ →
    (∀ B ∈ pieces, Region d B a) →
    (∀ B ∈ pieces, ∀ l ∈ d.A, (contact L B l).Nonempty → a ≤ (contact L B l).card) →
    (∀ B ∈ pieces, ∀ x ∈ B, a ≤ ((B.filter fun u => rounded p d u = rounded p d x).card:ℝ)) →
    (reachedNew d.G L P W (f 0) v pieces a).card < ⌈19/δ^2⌉₊ :=
  few_new_of_rates hd hs he (WeightRates.fixed hd he)
end
end AHC.State.Sample
