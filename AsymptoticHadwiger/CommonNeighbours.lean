import AsymptoticHadwiger.ReserveRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}
variable {ι : Type} {D : Finset ι} {K : ℕ} {r : ℝ} {P : ι → Finset V}

open Filter Real

/-- Common-neighbour condition on S relative to X, indexed by the
nonempty sets of roots. -/
def Common (G : SimpleGraph V) (S X : Finset V) (K : ℕ) (ξ : ℝ) (t : ℕ) :=
  ∀ (ι : Type) (D : Finset ι) (P : ι → Finset V), D.Nonempty →
    (∀ i ∈ D, P i ⊆ S) → (∀ i ∈ D, (P i).Nonempty) → (∀ i ∈ D, (P i).card ≤ K) →
    (∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (P i) (P j)) →
    ∃ B ⊆ D, (B.card:ℝ) ≤ ξ^3*t ∧ ∃ f : ι → V,
      Set.InjOn f ↑(D \ B) ∧ ∀ i ∈ D \ B, f i ∉ S ∪ X ∧ ∀ v ∈ P i, G.Adj v (f i)

theorem room_for_roots (hd : 0 < ξ) (hs : ξ < 1) (hr : 0 < r) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, ξ^3*t + K*(t:ℝ)^(1-r/5) ≤ ξ^2*t := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have pos : 0 < ξ^2*(1-ξ) := mul_pos (by positivity) (sub_pos.mpr hs)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    lim.eventually ((tendsto_rpow_atTop (by linarith : 0 < r/5)).eventually_ge_atTop
      (K/(ξ^2*(1-ξ))))] with t ht h
  have hp : 0 < (t:ℝ) := by positivity
  change K/(ξ^2*(1-ξ)) ≤ (t:ℝ)^(r/5) at h
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp h)
    (by positivity : 0 ≤ (t:ℝ)^(1-r/5))
  rw [mul_right_comm ((t:ℝ)^(r/5)),← rpow_add hp,show r/5+(1-r/5) = 1 by ring,rpow_one] at l
  linarith only [l]

variable {Y : Finset V}

theorem Common.assign (common : Common G S X K ξ t) (dis : Disjoint S X)
    (sub : Y ⊆ S) (card : Y.card = min t (S.card - ⌈ξ^2*t⌉₊))
    (degree : ∀ v ∈ S, ((S.filter fun u => u ≠ v ∧ ¬G.Adj v u).card:ℝ) ≤ (t:ℝ)^(1-r/5))
    (room : ξ^3*t + K*(t:ℝ)^(1-r/5) ≤ ξ^2*t)
    (ne : D.Nonempty) (inside : ∀ i ∈ D, P i ⊆ Y) (used : ∀ i ∈ D, (P i).Nonempty)
    (small : ∀ i ∈ D, (P i).card ≤ K)
    (apart : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (P i) (P j)) :
    ∃ f : ι → V, Set.InjOn f ↑D ∧ ∀ i ∈ D, f i ∉ Y ∪ X ∧ ∀ v ∈ P i, G.Adj v (f i) := by
  obtain ⟨B,b,num,f,inj,ok⟩ := common ι D P ne (fun i m => (inside i m).trans sub) used small apart
  obtain ⟨i,m⟩ := ne
  obtain ⟨v,h⟩ := used i m
  letI : Nonempty V := ⟨v⟩
  have pos := card_pos.mpr (show Y.Nonempty from ⟨v,inside i m h⟩)
  have many : ⌈ξ^2*t⌉₊ ≤ (S \ Y).card := by rw [card_sdiff_of_subset sub]; omega
  have enough : (B.card:ℝ) + K*(t:ℝ)^(1-r/5) ≤ (S \ Y).card :=
    ((add_le_add_left num _).trans room).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr many))
  obtain ⟨g,gInj,gOk⟩ := reserve sub degree (fun i m => inside i (b m)) (fun i m => small i (b m)) enough
  let a := fun i => if i ∈ B then g i else f i
  refine ⟨a,?_,?_⟩
  · intro i di j dj e
    unfold a at e
    split at e <;> rename_i hi <;> split at e <;> rename_i hj
    · exact gInj hi hj e
    · exact ((ok j (mem_sdiff.mpr ⟨dj,hj⟩)).1 (mem_union_left _ (e ▸ (mem_sdiff.mp (gOk i hi).1).1))).elim
    · exact ((ok i (mem_sdiff.mpr ⟨di,hi⟩)).1 (mem_union_left _ (e.symm ▸ (mem_sdiff.mp (gOk j hj).1).1))).elim
    exact inj (mem_sdiff.mpr ⟨di,hi⟩) (mem_sdiff.mpr ⟨dj,hj⟩) e
  intro i m
  unfold a
  split
  · rename_i k
    obtain ⟨u,v⟩ := mem_sdiff.mp (gOk i k).1
    exact ⟨fun h => (mem_union.mp h).elim v (disjoint_left.mp dis u),(gOk i k).2⟩
  rename_i k
  have q := ok i (mem_sdiff.mpr ⟨m,k⟩)
  exact ⟨fun h => q.1 (union_subset_union sub Subset.rfl h),q.2⟩
end
end AHC.Earlier
