import AsymptoticHadwiger.Weighted
import AsymptoticHadwiger.Sharpness

/-! Precise targets for the main results. The definitions in Goals are
propositions, with no declarations asserting their truth. -/
namespace AHC
open Filter Finset

def AsymptoticList (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    HadAtMost G t → (listChromatic G : ℝ) ≤ (L+ε)*t

def AsymptoticCliqueFree (s : ℕ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    HadAtMost G t → G.CliqueFree s → (listChromatic G : ℝ) ≤ (L+ε)*t

def UniformDual (L α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (A : Finset V) (E : Multiset (Finset V)), Input t α G A E →
      ∀ w, Dual G E w → objective A L w ≤ (L+ε)*t

namespace Goals

/-- Theorem 1. -/
def main : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    HadAtMost G t → G.chromaticNumber ≤ listChromatic G ∧
      (listChromatic G : ℝ) ≤ (2+ε)*t

/-- Theorem 2. -/
def boundedClique : Prop := ∀ s : ℕ, 3 ≤ s → AsymptoticCliqueFree s 1

/-- Theorem 3, first assertion. -/
def covering : Prop := ∀ δ : ℝ, 0 < δ → δ ≤ 0.01 → UniformCover (2+δ) (δ^2/100)

/-- Theorem 3, both assertions. -/
def weighted : Prop := covering ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ 0.01 → UniformDual (2+δ) (δ^2/100)

/-- Theorem 4. -/
def transfer : Prop := ∀ L α : ℝ, 2 ≤ L → L ≤ 11/5 → 0 < α →
  TransferInput L α → AsymptoticList L

/-- The displayed sixfold-logarithm bound in Section 17. -/
def explicitError : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    HadAtMost G t → (listChromatic G : ℝ) ≤
      (2 + 2 / (Real.log^[6] (t : ℝ))^((1 : ℝ)/1000))*t
end Goals

theorem UniformCover.dual {L α : ℝ} (h : UniformCover L α) (pos : 0 < L) :
    UniformDual L α := by
  intro ε he
  filter_upwards [h (ε/L) (by positivity)] with t ht
  intro V _ _ G A E i w hw
  obtain ⟨μ,cover,bd⟩ := ht V G A E i
  calc
    _ ≤ L * ∑ I, μ I := cover.dual_bound pos hw
    _ ≤ L * ((1+ε/L)*t) := mul_le_mul_of_nonneg_left bd pos.le
    _ = (L+ε)*t := by field_simp

theorem weighted_iff_covering : Goals.weighted ↔ Goals.covering :=
  ⟨And.left, fun c => ⟨c,fun δ hd hu => (c δ hd hu).dual (by positivity)⟩⟩

/-- The deduction at the end of Section 1. This proves the implication only. -/
theorem introduction_reduction : Goals.covering → Goals.transfer → Goals.main := by
  intro cover transfer ε he
  let δ := min (ε/2) 0.01
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 0.01 := min_le_right _ _
  have err : 0 < ε-δ := by linarith [show δ ≤ ε/2 from min_le_left _ _]
  have tr := transfer (2+δ) (δ^2/100) (by linarith) (by linarith) (by positivity)
    ((cover δ hd hu).transferInput (by linarith))
  filter_upwards [tr (ε-δ) err] with t ht
  intro V _ G hm
  refine ⟨ordinary_le_list G, ?_⟩
  simpa only [show 2+δ+(ε-δ) = 2+ε by ring] using ht V G hm

/-- No coefficient below 1 works in Theorem 2, for any fixed s ≥ 3. -/
theorem optimal_lower {s : ℕ} (hs : 3 ≤ s) {L : ℝ} (lo : L < 1) :
    ¬ AsymptoticCliqueFree s L := by
  intro bound
  obtain ⟨t,ht⟩ := eventually_atTop.mp (bound ((1-L)/2) (by linarith))
  obtain ⟨hm,hc,eq⟩ := sharpness t s hs
  have h := ht (t+1) (by omega) _ (exampleGraph t) hm hc
  rw [eq] at h
  exact (not_lt_of_ge h) (by
    have := mul_lt_mul_of_pos_right (show L+(1-L)/2 < 1 by linarith)
      (show (0:ℝ) < ↑(t+1 : ℕ) by positivity)
    simpa only [one_mul] using this)

end AHC
