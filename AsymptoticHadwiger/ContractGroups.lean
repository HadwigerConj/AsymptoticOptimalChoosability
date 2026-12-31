import AsymptoticHadwiger.RootGroups
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}
variable {ι : Type} {D : Finset ι} {K : ℕ} {r : ℝ} {P : ι → Finset V}

variable {B : ι → Finset V} {W Y : Finset V}

theorem Common.contract_groups [Fintype ι] (hd : 0 < ξ)
    (common : Common G S X ⌈1/ξ⌉₊ ξ t) (dis : Disjoint S X)
    (sub : Y ⊆ S) (card : Y.card = min t (S.card - ⌈ξ^2*t⌉₊))
    (degree : ∀ v ∈ S, ((S.filter fun u => u ≠ v ∧ ¬G.Adj v u).card:ℝ) ≤ (t:ℝ)^(1-r/5))
    (room : ξ^3*t + ⌈1/ξ⌉₊*(t:ℝ)^(1-r/5) ≤ ξ^2*t)
    (inside : ∀ i, P i ⊆ Y) (used : ∀ i, (P i).Nonempty)
    (ordinary : ∀ i, B i ⊆ X) (left : W ⊆ X)
    (apart : ∀ i j, i ≠ j → Disjoint (P i ∪ B i) (P j ∪ B j))
    (free : ∀ i, Disjoint W (P i ∪ B i))
    (attach : ∀ i, ∀ x ∈ B i, ∃ a ∈ P i, G.Adj a x)
    (touch : ∀ i j, i ≠ j → ∃ x ∈ P i ∪ B i, ∃ y ∈ P j ∪ B j, G.Adj x y)
    (selected : ∀ i, 2*ξ*(P i).card ≤ ∑ x ∈ B i, w x)
    (cap : ∀ i, ∑ x ∈ B i, w x ≤ 2) :
    ∃ c : ι → V, Groups G W P B c := by
  have small (i) : (P i).card ≤ ⌈1/ξ⌉₊ := by
    have b : ((P i).card:ℝ) ≤ 1/ξ := (le_div_iff₀ hd).mpr (by linarith only [selected i,cap i])
    exact Nat.cast_le.mp (b.trans (Nat.le_ceil _))
  have choice : ∃ c : ι → V, Function.Injective c ∧
      ∀ i, c i ∉ Y ∪ X ∧ ∀ v ∈ P i, G.Adj v (c i) := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨isEmptyElim,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
    | inr h =>
      obtain ⟨c,inj,ok⟩ := common.assign dis sub card degree room (D:=(univ : Finset ι))
        univ_nonempty (fun i _ => inside i) (fun i _ => used i) (fun i _ => small i)
        (fun i _ j _ n => (apart i j n).mono subset_union_left subset_union_left)
      exact ⟨c,fun i j e => inj (mem_univ i) (mem_univ j) e,fun i => ok i (mem_univ i)⟩
  obtain ⟨c,inj,ok⟩ := choice
  refine ⟨c,apart,free,?_,inj,attach,fun i => (ok i).2,touch⟩
  intro i
  exact ⟨fun a => (ok i).1 (mem_union_right _ (left a)),
    fun j a => (ok i).1 (union_subset_union (inside j) (ordinary j) a)⟩
end
end AHC.Earlier
