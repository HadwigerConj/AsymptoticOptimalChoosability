import AsymptoticHadwiger.ContractedEstimate
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}


def scaleExponent (ξ r : ℝ) : ℝ := ξ*r/10000000000

theorem earlier_named {α L ξ r : ℝ} (transfer : TransferInput L α)
    (hL : 2 ≤ L) (hu : L ≤ 11/5) (hd : 0 < ξ) (tiny : ξ < 1/100000000)
    (int : ∃ K : ℕ, ξ*K = 1) (ha : ξ/10000000000 < α) (hr : 0 < r) (cap : r ≤ 1) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ (G : SimpleGraph ℕ) (X S Y : Names) (E : Images) (z : ℕ → ℝ),
    HadAtMost G t → (X.card:ℝ) ≤ (t:ℝ)^(1+scaleExponent ξ r) →
    Disjoint Y X → Run.Sparse G Y t r → Common G Y X ⌈1/ξ⌉₊ ξ t →
    S ⊆ Y → S.card = min t (Y.card - ⌈ξ^2*t⌉₊) →
    (∀ J ∈ E, 2 ≤ J.card ∧ J.card ≤ ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊) →
    exclusionCost ((t:ℝ)^(-(r/40))) E ≤ 2*t →
    LocalBound G X E ⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊ z →
    ∑ v ∈ X, adjusted G S L t z v ≤ (L+20*ξ)*t := by
  obtain ⟨K,hK⟩ := int
  have hs : ξ < 1 := by linarith
  have hg : 0 < ξ*r/1000 := by positivity
  have gr : ξ*r/1000 ≤ r/1000 := by linarith only [mul_le_mul_of_nonneg_right hs.le hr.le]
  have ell : scaleExponent ξ r ≤ ξ/10000000000 := by
    unfold scaleExponent
    linarith only [mul_le_mul_of_nonneg_left cap hd.le]
  have he : 2*scaleExponent ξ r < 1/100000 := by linarith only [tiny,ell]
  have small : 2*scaleExponent ξ r < ξ*r/1000/1000 := by
    unfold scaleExponent
    linarith only [hg]
  filter_upwards [Run.outcome (η:=scaleExponent ξ r) (by linarith only [he]) hr hd hs.le hL hu,
    search_bounds hd hg gr small,room_for_roots hd hs hr ⌈1/ξ⌉₊,
    Run.finish transfer hd hL he (ell.trans ha.le)] with t outcome bounds room finish
  intro G X S Y E z minor size apart degree common sub card sizes cost loc
  let p : Plan := ⟨G,X,S,z,E,L,ξ,r,t,⌈(t:ℝ)^(2*scaleExponent ξ r)⌉₊,K⟩
  have sound : p.Sound := by
    refine ⟨loc,card.trans_le (min_le_left _ _),apart.mono_left sub,hd,hK,hL,hu,hr,bounds,sizes,?_⟩
    have eq : p.base 0 = (t:ℝ)^(-(r/40)) := by simp [Plan.base,Plan.power,p]
    rw [eq]
    exact cost
  obtain ⟨z',live,gain⟩ := outcome p Y rfl rfl rfl rfl sound size sub degree
  exact finish p rfl rfl rfl rfl cap sound minor size z' live
    (live.connect sound common apart sub card degree room) gain
end
end AHC.Earlier
