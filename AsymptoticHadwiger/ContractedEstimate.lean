import AsymptoticHadwiger.FinalGroups
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}

namespace Run
variable {z : Run p} {i : Roots p.S p.t} {reward : ℝ}


theorem total_score (z : Run p) :
    ∑ v ∈ groupRoots ↥z.stage.A z.stage.W, score z.stage.W z.block p.w v =
      mass p z.stage.A z.groups := by
  rw [group_score]
  exact sum_attach z.stage.A (fun a => ∑ x ∈ (z.groups a).block, p.w x)

theorem Live.total (h : p.Sound) (live : Live F z) :
    (∑ v ∈ p.X, p.w v) ≤
      (∑ v ∈ univ \ groupRoots ↥z.stage.A z.stage.W, score z.stage.W z.block p.w v) +
      (∑ v ∈ groupRoots ↥z.stage.A z.stage.W, score z.stage.W z.block p.w v) + 8*p.ξ*p.t := by
  have eq : (∑ v ∈ p.support, p.w v) = ∑ v ∈ p.X, p.w v := by
    apply sum_subset (filter_subset _ _)
    intro v m off
    have zero : p.z v = 0 := (h.loc.range v m).resolve_right fun b =>
      off (mem_filter.mpr ⟨m,lt_of_le_of_lt (by positivity) b.1⟩)
    simp [Plan.w,adjusted,zero]
  rw [ordinary_score (live.1.apart h),all_ordinary,total_score,← eq]
  linarith only [live.2.balance,live.1.ledger.deleted,
    mul_nonneg h.positive.le (Nat.cast_nonneg (α:=ℝ) p.t)]

theorem finish {η α L ξ : ℝ} (transfer : TransferInput L α)
    (hd : 0 < ξ) (hL : 2 ≤ L) (he : 2*η < 1/100000) (ha : η ≤ α) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ p : Plan, p.t = t → p.L = L → p.ξ = ξ →
    p.m = ⌈(t:ℝ)^(2*η)⌉₊ → p.r ≤ 1 → p.Sound → HadAtMost p.G p.t →
    (p.X.card:ℝ) ≤ (t:ℝ)^(1+η) →
    ∀ z : Run p, Live ∅ z → (∃ c, Groups p.G z.stage.W z.roots z.block c) →
    p.L*(∑ j, (z.level j-1)) - 10*p.ξ*p.t ≤ mass p z.stage.A z.groups →
    (∑ v ∈ p.X, p.w v) ≤ (p.L+20*p.ξ)*p.t := by
  filter_upwards [terminal transfer hd hL he ha] with t applyBound
  intro p et eL ed em hr h minor size z live groups gain
  subst t L ξ
  obtain ⟨c,g⟩ := groups
  obtain ⟨stamp,inj,started⟩ := live.clock h
  have ok := live.1
  have sep := ok.apart h
  have len := translated_bounds sep ok.whereAt ok.size
  have cost := (translated_cost sep ok.whereAt (p.base z.stage.l)).trans_le ok.ledger.cost_bound
  have level := h.exponent ok.level
  have cap : p.power z.stage.l ≤ 13/500 := by linarith only [level,hr]
  refine applyBound (level:=z.level) (g.contracted minor) ?_
    (fun I m => ⟨(len I m).1,(len I m).2.1.trans_eq em⟩) (fun I m => (len I m).2.2) cap cost
    (live.restoration h g) (roots_card h.rootSize) (fun j => live.2.past _ (notMem_empty j))
    stamp inj started (by rw [total_score]; exact gain) (live.total h)
  have eq := all_ordinary z.stage.A z.stage.W
  unfold ordinaryNames at eq
  rw [← card_image_of_injective _ (names_injective sep),eq]
  exact (Nat.cast_le.mpr (card_le_card ok.ordinary)).trans size
end Run
end
end AHC.Earlier
