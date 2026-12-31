import AsymptoticHadwiger.PromotionSets
import AsymptoticHadwiger.CellSpan

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G J : SimpleGraph V} {P : V → Set V}
  {X D L S U : Finset V} {t n k : ℕ} {r ξ : ℝ} {x y : V}

open Cells Local
variable [DecidableEq V] {H Y T : Finset V} {q a b : ℝ} {d : ℕ}


omit [DecidableEq V] in
theorem rooted_connected (h : Rooted G x S) (m : x ∈ S) :
    (G.induce (↑S : Set V)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x,m⟩,?_⟩
  intro y
  obtain ⟨_,p⟩ := h y y.property
  exact p.reach m y.property

theorem front_gain (G : SimpleGraph V) (S U : Finset V) (m : y ∈ T) :
    (front G S U).card + degreeIn G (U \ front G S U) y ≤ (front G (S ∪ T) U).card := by
  let N := (U \ front G S U).filter (G.Adj y)
  have d : Disjoint (front G S U) N :=
    disjoint_left.mpr fun _ u w => (mem_sdiff.mp (mem_filter.mp w).1).2 u
  change _ + N.card ≤ _
  rw [← card_union_of_disjoint d]
  apply card_le_card
  intro z n
  rcases mem_union.mp n with h|h
  · obtain ⟨a,v,b,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,v,mem_union_left T b,e⟩
  obtain ⟨a,e⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(mem_sdiff.mp a).1,y,mem_union_right S m,e⟩

/-- Select a connected set with maximal neighbourhood. The cost of
a path is charged to the new neighbours of its endpoint. -/
theorem root_selection (m : x ∈ H) (path : ∀ y ∈ Y,
      ∃ T ⊆ H, y ∈ T ∧ T.card ≤ d+1 ∧ Rooted G x T)
    (cap : ∀ S ⊆ H, (G.induce (↑S : Set V)).Connected →
      (S.card:ℝ) ≤ b → ((front G S U).card:ℝ) ≤ a)
    (pos : 0 < q) (one : 1 ≤ b) (room : q + (d+1:ℝ)*(a+q) ≤ b*q) :
    ∃ S ⊆ H, (G.induce (↑S : Set V)).Connected ∧ (S.card:ℝ) ≤ b ∧
      ∀ y ∈ Y, (degreeIn G (U \ front G S U) y:ℝ) ≤ q := by
  let C := H.powerset.filter fun S => x ∈ S ∧ Rooted G x S ∧ (S.card:ℝ) ≤ b ∧
    (S.card:ℝ)*q ≤ q+(d+1:ℝ)*(front G S U).card
  have init : ({x} : Finset V) ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),
      mem_singleton_self _,?_,by simpa using one,?_⟩
    · intro y h
      rw [mem_singleton.mp h]
      exact ⟨0,.nil⟩
    simp only [card_singleton,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨S,h,best⟩ := exists_max_image C (fun S => (front G S U).card) ⟨_,init⟩
  obtain ⟨e,i,l,k,cost⟩ := mem_filter.mp h
  have s := mem_powerset.mp e
  have con := rooted_connected l i
  refine ⟨S,s,con,k,?_⟩
  intro y j
  by_contra! bad
  obtain ⟨T,u,w,g,r⟩ := path y j
  have add : ((S ∪ T).card:ℝ)*q ≤ (S.card:ℝ)*q + (d+1:ℝ)*q := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ pos.le
    exact_mod_cast (card_union_le S T).trans (Nat.add_le_add_left g S.card)
  have gain : ((front G S U).card:ℝ) + q < (front G (S ∪ T) U).card := by
    apply lt_of_lt_of_le (add_lt_add_right bad _)
    exact_mod_cast front_gain G S U w
  have a₀ := mul_le_mul_of_nonneg_left (cap S s con k)
    (by positivity : 0 ≤ (d:ℝ)+1)
  have a₁ := mul_le_mul_of_nonneg_left gain.le (by positivity : 0 ≤ (d:ℝ)+1)
  have n : S ∪ T ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset s u),
      mem_union_left _ i,l.union r,?_,?_⟩
    · apply le_of_mul_le_mul_right _ pos
      linarith only [add,cost,a₀,room]
    linarith only [add,cost,a₁]
  have bnd := Nat.cast_le (α := ℝ) |>.mpr (best _ n)
  linarith only [bnd,gain,pos]

end
end AHC.Levels
