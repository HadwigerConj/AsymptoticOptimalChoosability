import AsymptoticHadwiger.InputState
import AsymptoticHadwiger.InitialRates
import AsymptoticHadwiger.CertificateCost
import AsymptoticHadwiger.CoverDuality

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open Real Filter
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A : Finset V} {E : Multiset (Finset V)} {w : V → ℝ} {t : ℕ} {δ : ℝ}

theorem Numbering.comparison (b : Numbering V) (hd : 0 < δ) (ht : 1 < (t : ℝ))
    (i : Input t (δ^2/100) G A E) (dual : Dual G E w) :
    let p := paperParams δ hd t ht
    let s := (t:ℝ)^(1+δ^2/100)
    2 * p.R ≤ p.β * p.ρ → p.τ ≤ p.β →
    (b.names.card : ℝ) ≤ 2*s ∧ ∃ e, Extremal p (b.graph G) b.names e ∧
      objective A (2+δ) w / (2+δ) ≤ value p e + 9*p.β*s := by
  intro p s small tau
  have tp : 0 < (t:ℝ) := by linarith
  have big : (t:ℝ) ≤ s := by
    simpa using rpow_le_rpow_of_exponent_le ht.le
      (show (1:ℝ) ≤ 1+δ^2/100 by nlinarith)
  have roots : (A.card : ℝ) ≤ t := by exact_mod_cast i.minor.clique_card i.clique
  have n : (b.names.card : ℝ) ≤ 2*s := by
    rw [names,card_image_of_injective _ b.left.injective,
      ← card_sdiff_add_card_eq_card (subset_univ A), Nat.cast_add]
    exact (add_le_add i.small (roots.trans big)).trans (by rw [two_mul])
  have costBd : AHC.cost t E ≤ 4*s := by
    unfold s at *
    linarith only [i.total,i.small,big]
  have start := b.input_valid hd ht i dual
  have q : 0 < p.q := rpow_pos_of_pos tp _
  have rho : 0 < p.ρ := rpow_pos_of_pos tp _
  obtain ⟨e,h⟩ := maximum_state q (encode_minor (by exact_mod_cast ht.le) i.minor b.inj) start
  refine ⟨n,e,h,?_⟩
  have comp := (h.maximum _ start).trans (h.toValid.score_bound rho small)
  rw [b.input_score hd ht i w] at comp
  linarith only [comp, mul_le_mul_of_nonneg_left n p.hb.le,
    mul_le_mul_of_nonneg_left costBd p.hb.le,
    mul_le_mul_of_nonneg_right tau (Nat.cast_nonneg (α := ℝ) A.card),
    mul_nonneg p.hb.le (tp.le.trans big)]

def ExtremalBound : Prop :=
  ∀ δ : ℝ, ∀ hd : 0 < δ, δ ≤ 0.01 → ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    ∀ ht : 1 < (t:ℝ), let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
      (U.card : ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d → value p d ≤ (1+ε)*t

theorem weighted_of_extremalBound (h : ExtremalBound) : Goals.weighted := by
  apply weighted_iff_dual.mpr
  intro δ hd hs ε he
  let η := ε/(2*(2+δ))
  have hp : 0 < η := by unfold η; positivity
  filter_upwards [h δ hd hs η hp, initial_rates hd hs hp, eventually_gt_atTop (1:ℕ)]
    with t bound rates large
  have ht : 1 < (t:ℝ) := by exact_mod_cast large
  intro W _ _ H B D i u dual
  cases isEmpty_or_nonempty W with
  | inl empty =>
    rw [show B = ∅ from Subsingleton.elim _ _]
    simp [objective]
    positivity
  | inr ne =>
    obtain ⟨small,tau,loss⟩ := rates ht
    obtain ⟨n,e,ext,comp⟩ := (Numbering.make W).comparison hd ht i dual small tau
    have z := comp.trans (add_le_add (bound ht _ _ _ n ext) loss)
    apply ((div_le_iff₀ (by positivity : 0 < 2+δ)).mp z).trans
    apply le_of_eq
    unfold η
    field_simp
    ring

end
end AHC.State
