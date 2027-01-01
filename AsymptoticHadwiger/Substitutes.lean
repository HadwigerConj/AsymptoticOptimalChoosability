import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.FixedTests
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

/-- Lemma 18. Section 8 supplies the configuration and both gains.
The scale z = t^(1/1000) keeps the exponents integral in the conclusion. -/
theorem substitutes_lemma_of_rates (hd : 0 < δ) (hs : δ ≤ 0.01) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W S : Names} {J : Set ℕ} {f : ℕ → ℕ}
      {n i j u : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ},
    Designations p d y δ L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    SubstituteConclusions U p d y (scale t) L C P W S f n g := by
  filter_upwards [rates₀.big,rates₀.pattern,rates₀.room hd hs,route_of_rates hd hs rates₀]
    with t big many room rt
  intro ht p y F U d vld small L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g s
  obtain ⟨nr,rho,rank,un,_,sz⟩ := scale_budget hd hs ht big small
  have space : SamplingSpace p U (scale t) := ⟨big,nr,rho,rank,un⟩
  have rm : Room p := room ht
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have test : TestBounds p y (scale t) := by rw [ey]; exact test_bounds hd ht big sz
  have app (v l : ℕ) (h : RouteData p d y L C P W J f n j v i l) :=
    (rt ht vld small s.setup h).2.2
  let V := substitutes p d y L C S (f 0)
  let D : Finset Names := {I₀.erase (f 0),I₁.erase (f 0),insert i I₂}
  have get (v) (m : v ∈ V) : Substitute p d y L C S (f 0) v := (mem_filter.mp m).2
  have info (v) (m : v ∈ V) := s.info test vld rm (app v) (get v m)
  have edge (x) (m : x ∈ V) (v) (k : v ∈ V) (ne : x ≠ v)
      (b : PairBudget p d y S x v D) :=
    s.adjacent test vld rm (get x m) (get v k) ne (info x m) (info v k) b
  have pass (K) (m : K ∈ D) : K ⊆ d.live ∧ Pass p.q p.θ d.E K := by
    obtain ⟨a,b,_⟩ := s.fixed_tests test vld K m
    exact ⟨a,b⟩
  have mass := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) s.small).trans many
  have vc : V ⊆ C := filter_subset _ _
  have single (x) (m : x ∈ V) := (get x m).1.sample
  have pairs : PairTests p d V D (scale t^300) := by
    rw [ey] at single edge
    exact pair_tests_scale big vld nr rho rank (vc.trans s.setup.rules.sub) single mass pass edge
  refine ⟨?_,fun v m => ⟨(info v m).all,(info v m).heavy⟩,
    fun x m v k ne sample => edge x m v k ne (Or.inl sample),pairs.few,?_⟩
  · rintro v extra e ⟨l,priv,miss,seen⟩ t m
    exact (mem_union.mp m).elim
      ((s.off_path test vld rm extra e priv seen).2 t)
      (fun a => s.off_return (app v) extra e priv seen miss t a)
  intro T sub I act common
  have pr := pairs.mono sub
  have family := s.setup.rules.family (sub.trans vc) act pr.few common
  have row := s.setup.rules.row_tests (sub.trans vc) common pr.tests pr.pair
  rw [ey] at family
  have qt : p.q = (scale t^30)⁻¹ := by
    change (t:ℝ)^(-(0.03:ℝ)) = _
    rw [rpow_neg (by linarith : 0 ≤ (t:ℝ)),scale_pow ht]
    norm_num
  have th : p.θ = (scale t^5)⁻¹ := by
    change (t:ℝ)^(-(0.005:ℝ)) = _
    rw [rpow_neg (by linarith : 0 ≤ (t:ℝ)),scale_pow ht]
    norm_num
  refine ⟨family_size space vld family,test_isolation space vld qt th ?_ ?_ act row⟩
  · unfold D
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (by simp)) 1)
  intro K m
  have b : ((S.card+1:ℕ):ℝ) < 2^(S.card+1) := by exact_mod_cast Nat.lt_two_pow_self (n:=S.card+1)
  exact (Nat.cast_le.mpr (s.fixed_tests test vld K m).2.2).trans (b.le.trans mass)

theorem substitutes_lemma (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W S : Names} {J : Set ℕ} {f : ℕ → ℕ}
      {n i j u : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ},
    Designations p d y δ L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    SubstituteConclusions U p d y (scale t) L C P W S f n g :=
  substitutes_lemma_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))
end
end AHC.State.Sample
