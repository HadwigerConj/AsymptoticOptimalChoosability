import AsymptoticHadwiger.FinalCost
import AsymptoticHadwiger.EarlierAccounting
import AsymptoticHadwiger.RootGroups
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}
variable {ι : Type} {D : Finset ι} {K : ℕ} {r : ℝ} {P : ι → Finset V}

open Filter Real

/-- The terminal application of the weighted hypothesis of Theorem 4.
The multiset is the final list of exclusions after all identifications. -/
theorem terminal {η α : ℝ} (transfer : TransferInput L α)
    (hd : 0 < ξ) (hL : 2 ≤ L) (he : 2*η < 1/100000) (ha : η ≤ α) :
    ∀ᶠ t : ℕ in atTop, ∀ {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
      {G : SimpleGraph V} {S : Finset V} {E : Multiset (Finset V)}
      {w f : V → ℝ} {level : R → ℝ} {r b total : ℝ},
    HadAtMost G t → ((univ \ S).card:ℝ) ≤ (t:ℝ)^(1+η) →
    (∀ I ∈ E, 2 ≤ I.card ∧ I.card ≤ ⌈(t:ℝ)^(2*η)⌉₊) →
    (∀ I ∈ E, (I ∩ S).card ≤ 1) →
    b ≤ 13/500 → exclusionCost ((t:ℝ)^(-b)) E ≤ 3*t →
    Restoration G S E w f r →
    Fintype.card R = t → (∀ j, r ≤ level j) →
    ∀ stamp : V → R, Set.InjOn stamp ↑S → (∀ v ∈ S, f v = level (stamp v)) →
    L*(∑ j, (level j-1)) - 10*ξ*t ≤ (∑ v ∈ S, w v) →
    total ≤ (∑ v ∈ univ \ S, w v) + (∑ v ∈ S, w v) + 8*ξ*t →
    total ≤ (L+20*ξ)*t := by
  filter_upwards [transfer ξ hd,final_cost he,eventually_ge_atTop 1] with t applyWeighted cost ht
  intro V R _ _ _ G S E w f level r b total minor size lengths roots hb budget a num large
    stamp unique started selected loss
  obtain ⟨sz,bill⟩ := cost hb lengths budget
  have bound : Input t α G S E := by
    have h : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    refine ⟨minor,a.clique,size.trans (rpow_le_rpow_of_exponent_le h (by linarith)),sz,?_⟩
    linarith only [bill,Nat.cast_nonneg (α:=ℝ) (univ \ S).card]
  exact a.account (applyWeighted V G S E bound roots _ a.dual) hd hL num large
    stamp unique started selected loss

def groupRoots (ι : Type) [Fintype ι] (W : Finset V) : Finset (ι ⊕ ↥W) :=
  univ.image Sum.inl

theorem Groups.root_clique [Fintype ι] {W : Finset V} {B : ι → Finset V} {c : ι → V}
    (s : Groups G W P B c) :
    (contract G W P B c).IsClique ↑(groupRoots ι W) := by
  have e : (↑(groupRoots ι W) : Set (ι ⊕ ↥W)) = Set.range Sum.inl := by
    ext x
    simp [groupRoots]
  rw [e]
  exact s.clique

theorem ordinary_card (ι : Type) [Fintype ι] (W : Finset V) :
    (univ \ groupRoots ι W).card = W.card := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_sum,Fintype.card_coe,
    groupRoots,card_image_of_injective _ Sum.inl_injective,card_univ]
  omega
end
end AHC.Earlier
