import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.Separator
import AsymptoticHadwiger.OrdinaryVertices
import AsymptoticHadwiger.Anchor

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}

open Real Filter
variable {δ ε : ℝ} {hd : 0 < δ} {t : ℕ} {ht : 1 < (t:ℝ)}


theorem NoCut.connected (no : NoCut p U d) (v : Valid p F U d)
    (small : (Z.card:ℝ) ≤ (p.t:ℝ)^(0.99998:ℝ)) (ne : (d.O \ Z).Nonempty) :
    Joined d.G (d.O \ Z) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨H,part,j,h⟩ := component d.G hx
  rcases part.1.ssubset_or_eq with lt|eq
  case inr => rwa [← eq]
  let b : Boundary := ⟨H,d.A,∅,id⟩
  have k : b.paired = ∅ := by simp [b,paired,seconds]
  have l : b.labels = d.A := by simp [b,labels]
  have m : b.border = d.A := by rw [border,k,empty_union]
  have a : b.Paired d := by
    refine ⟨part.1.trans sdiff_subset,by rw [k]; exact empty_subset _,Subset.rfl,
      by simp [k],by simp [b],by simp [b],by simp [b],?_⟩
    rw [l]
    intro i hi y hy n
    exact ⟨n,i,b.self_part _,y,b.self_part _,v.actual _ (v.active hi) _ (v.active hy)
      (v.clique _ hi _ hy n)⟩
  let Y := (d.O \ Z) \ H
  have out : b.Outside d Y := by
    refine ⟨sdiff_subset.trans sdiff_subset,by simp [k],sdiff_disjoint,?_⟩
    intro i hi y hy e
    rw [m]
    exact (mem_union.mp hy).resolve_left (fun u =>
      (mem_sdiff.mp u).2 (part.2 _ hi _ (mem_sdiff.mp u).1 e))
  have cut : b.Cut d Y Z := by
    refine ⟨a,out,⟨x,h⟩,?_,?_⟩
    · rw [k,sdiff_empty]
      obtain ⟨i,u,n⟩ := exists_of_ssubset lt
      exact ⟨i,mem_sdiff.mpr ⟨u,n⟩⟩
    · intro i u
      by_cases z : i ∈ Z
      · exact mem_union_right _ z
      apply mem_union_left
      by_cases y : i ∈ H
      · exact mem_union_left _ y
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨u,z⟩,y⟩)
  exfalso
  apply no b Y Z 0 cut small (by simp [Admissible]) (by
    simp only [cost,Multiset.map_zero,Multiset.sum_zero]; positivity)
  intro Q r _
  rw [m]
  apply card_le_one.mpr
  intro i hi y hy
  obtain ⟨iq,ia⟩ := mem_inter.mp hi
  obtain ⟨yq,ya⟩ := mem_inter.mp hy
  by_contra n
  exact r.label _ iq (v.active ia) _ yq (v.active ya) (v.clique _ ia _ ya n)

theorem connectivity_of_rounding_of_rates (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ), Matching.Rounds t →
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d →
      (1+ε/2)*t < value p d → ∀ Z : Names, (Z.card:ℝ) ≤ (t:ℝ)^(0.99998:ℝ) →
        Joined d.G (d.O \ Z) := by
  filter_upwards [separator_of_rounding_of_rates δ hd hs he rates₀,ordinary_nonempty_of_rates δ hd hs he rates₀,
    eventual_min_degree_of_rates δ hd he rates₀,big_margin_of_rates δ hd hs he rates₀] with t sep non deg room
  intro ht law p F U d n h high Z z
  apply (sep ht law F U d n h high).connected h.toValid z
  obtain ⟨i,hi⟩ := non ht F U d n h high
  have u := deg ht F U d h high i hi
  have sub : neighbours d i ⊆ d.O := fun _ m => (mem_neighbours.mp m).1
  have lt : (Z.card:ℝ) < (neighbours d i).card := by
    have tp : 0 < (t:ℝ) := by linarith
    linarith only [z,u,(room ht).2.1,mul_pos he tp]
  obtain ⟨x,hx,o⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp lt)
  exact ⟨x,mem_sdiff.mpr ⟨sub hx,o⟩⟩

theorem connectivity_of_rounding (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ), Matching.Rounds t →
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d →
      (1+ε/2)*t < value p d → ∀ Z : Names, (Z.card:ℝ) ≤ (t:ℝ)^(0.99998:ℝ) →
        Joined d.G (d.O \ Z) :=
  connectivity_of_rounding_of_rates δ hd hs he (WeightRates.fixed hd he)
end Boundary

end
end AHC.State
