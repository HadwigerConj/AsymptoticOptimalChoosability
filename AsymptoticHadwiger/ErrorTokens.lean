import AsymptoticHadwiger.ErrorEarlier
import AsymptoticHadwiger.LocalDistribution

/-! The variable-precision form of Lemma 24. -/
namespace AHC.Tokens
open Real Filter Finset Containers Earlier AHC.Quantitative
noncomputable section
open scoped Classical
variable {H₀ ξ η r L φ c : ℝ} {t : ℕ}

theorem estimates_finite {η : ℝ} (hr : 0 < r) (cap : r ≤ 1) (he : 0 < η)
    (small : 7*η ≤ r/10000)
    (B₀ : Budget H₀ t) (sr : Size H₀ r 1) (se : Size H₀ η 3) :
    ∀ {V : Type} (X : Finset V),
      (X.card:ℝ) ≤ (t:ℝ)^(1+η) →
      Estimates t ⌈(t:ℝ)^(2*η)⌉₊ (tokens ⌈(t:ℝ)^(2*η)⌉₊ X).card r := by
  have ht := B₀.time.le
  have big := B₀.power (B₀.upper (B₀.num 16)) (B₀.lower se)
  have log := B₀.polylog zero_lt_one (B₀.upper (B₀.num 1).recip)
    (B₀.upper (B₀.num 1)) (B₀.lower (sr.div (B₀.num 10000)))
  rw [one_mul,rpow_one] at log
  obtain ⟨rank,sz,num⟩ := counts ht he small big rfl
  intro W X size
  exact rates ht hr cap rfl (big.trans (rpow_le_rpow_of_exponent_le ht
    (by linarith))) log rank sz (num X size)

theorem test_family_finite {α : ℝ} (transfer : WeightedAt L α ξ t)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (int : ∃ K : ℕ, ξ*K = 1) (ha : ξ/10000000000 < α) (hr : 0 < r) (cap : r ≤ 1)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sr : Size H₀ r 1) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (X S Y : Finset V), HadAtMost G t → (X.card:ℝ) ≤ (t:ℝ)^(1+scaleExponent ξ r) →
    Disjoint Y X → Run.Sparse G Y t r → Common G Y X ⌈1/ξ⌉₊ ξ t →
    S ⊆ Y → S.card = min t (Y.card - ⌈ξ^2*t⌉₊) →
    ∃ W, Tests G X S ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊ t L ξ r W := by
  have he : 0 < scaleExponent ξ r := by unfold scaleExponent; positivity
  have small : 7*scaleExponent ξ r ≤ r/10000 := by
    unfold scaleExponent
    linarith only [hr,mul_le_mul_of_nonneg_right tiny.le hr.le]
  intro V _ _ G X S Y minor size apart degree common sub card
  exact (estimates_finite hr cap he small B₀ sr ((sx.mul sr).div (B₀.num 10000000000)) X size).family hr hL (card.trans_le (min_le_left _ _))
    (fun E z => earlier_bound_finite transfer hL hu hd tiny int ha hr cap B₀ sx sr G X S Y E z minor size apart degree common sub card)

theorem scale_finite (_he : 0 < η) (_hc : 0 < c) (hd : 0 < ξ) (hp : 0 < φ)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (se : Size H₀ η 3)
    (sf : Size H₀ φ 1) (sc : Size H₀ c 6) :
    ∀ ψ : ℝ, φ * (log t)^(-2/ξ) ≤ ψ → Scale t η ξ ψ c := by
  let d := min η (c/1000)
  have sd : Size H₀ d 10 := se.minimum (sc.div (B₀.num 1000))
  have sp := (sx.mul sf).div ((B₀.num 6).add ((B₀.num 10).mul sx))
  have lg := B₀.polylog sp.pos (B₀.upper sp.recip)
    (B₀.upper ((B₀.num 2).div sx)) (B₀.lower sd)
  have ht := B₀.time
  intro ψ low
  change 1 < (t:ℝ) at ht
  have pt := zero_lt_one.trans ht
  have lp := log_pos ht
  rw [neg_div,rpow_neg lp.le] at low
  have pos : 0 < ψ := lt_of_lt_of_le (by positivity) low
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at lg
  have b : 6+10*ξ ≤ ξ*ψ*(t:ℝ)^d := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low hd.le)
      (rpow_nonneg pt.le d))
    rw [show ξ*(φ*((log (t:ℝ))^(2/ξ))⁻¹)*(t:ℝ)^d = ξ*φ*(t:ℝ)^d/(log (t:ℝ))^(2/ξ)
      by ring,le_div_iff₀ (by positivity)]
    linarith only [lg]
  have above (x : ℝ) (l : d ≤ x) := b.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le ht.le l) (mul_nonneg hd.le pos.le))
  exact ⟨by exact_mod_cast pt,pos,by linarith only [hd,above η (min_le_left _ _)],
    by linarith only [hd,above (c/1000) (min_le_right _ _)]⟩

theorem local_distribution_finite {L α ξ r φ c : ℝ} (transfer : WeightedAt L α ξ t)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (int : ∃ K : ℕ, ξ*K = 1) (ha : ξ/10000000000 < α) (hr : 0 < r) (cap : r ≤ 1)
    (hp : 0 < φ) (hc : 0 < c)
    (B₀ : Budget H₀ t) (sx : Size H₀ ξ 1) (sr : Size H₀ r 1)
    (sf : Size H₀ φ 1) (sc : Size H₀ c 6) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (X S Y : Finset V), HadAtMost G t → (X.card:ℝ) ≤ (t:ℝ)^(1+scaleExponent ξ r) →
    Disjoint Y X → Run.Sparse G Y t r → Common G Y X ⌈1/ξ⌉₊ ξ t →
    S ⊆ Y → S.card = min t (Y.card - ⌈ξ^2*t⌉₊) →
    ∃ W : Finset (V → ℝ),
      (∀ w ∈ W, (∀ v ∈ X, 0 ≤ w v ∧ w v ≤ 2) ∧ (∑ v ∈ X, w v) ≤ 3*t) ∧
      log ((W.card:ℝ)+2) ≤ (t:ℝ)^(1-9*r/500) ∧
      ∀ D ⊆ X, ∀ ψ : ℝ, φ*(log t)^(-2/ξ) ≤ ψ → Sampled X D W t ξ ψ →
      ∀ {C : Type} [DecidableEq C] (P : V → Finset C),
      (∀ v ∈ D, (L*allowance G S L t v+100*ξ)*ψ*t ≤ ((P v).card:ℝ)) →
      ∀ j : C, Distribution G ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊ (D.filter fun v => j ∈ P v)
        (fun v => (1+10*ξ)/((P v).card:ℝ)) ∧
        ∀ v ∈ D, (if j ∈ P v then (1+10*ξ)/((P v).card:ℝ) else 0)
          ≤ (t:ℝ)^(-1+c/1000) := by
  have he : 0 < scaleExponent ξ r := by unfold scaleExponent; positivity
  have rates := scale_finite he hc hd hp B₀ sx ((sx.mul sr).div (B₀.num 10000000000)) sf sc
  intro V _ _ G X S Y minor size apart degree common sub card
  obtain ⟨W,a⟩ := test_family_finite transfer hL hu hd tiny int ha hr cap B₀ sx sr G X S Y minor size apart degree common sub card
  refine ⟨W,?_,a.count,?_⟩
  · intro w mem
    obtain ⟨low,high⟩ := a.bounded w mem
    exact ⟨low,high.trans (mul_le_mul_of_nonneg_right (by linarith only [hu,tiny])
      (Nat.cast_nonneg _))⟩
  intro D inc ψ lo sample C _ P len j
  obtain ⟨dist,prob⟩ := a.lists (P:=fun v => ((P v).card:ℝ)) (rates ψ lo) hL hu hd tiny
    size (Nat.le_ceil _) (card.trans_le (min_le_left _ _)) inc sample len
    (fun _ => Nat.cast_nonneg _) (filter_subset (fun v => j ∈ P v) D)
  exact ⟨dist,fun v m => by simpa only [mem_filter,m,true_and] using prob v m⟩

end
end AHC.Tokens
