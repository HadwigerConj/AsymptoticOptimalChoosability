import AsymptoticHadwiger.WindowRoots
import AsymptoticHadwiger.WindowChecks

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Earlier
variable {u} {i : Fin u.L} (R : u.Roots i G l q t H)


theorem Roots.dropped (s : S ⊆ R.roots)
    (card : S.card = min t (R.roots.card - ⌈u.ξ^2*t⌉₊)) :
    ((R.roots \ S).card:ℝ) ≤ u.ξ*t+⌈u.ξ^2*t⌉₊ := by
  have eq := card_sdiff_add_card_eq_card s
  have xp := u.pos
  by_cases m : t ≤ R.roots.card - ⌈u.ξ^2*t⌉₊
  · rw [card,min_eq_left m] at eq
    have b := congrArg (Nat.cast : ℕ → ℝ) eq
    rw [Nat.cast_add] at b
    linarith only [R.size,b,Nat.cast_nonneg (α:=ℝ) ⌈u.ξ^2*t⌉₊]
  rw [card,min_eq_right (le_of_not_ge m)] at eq
  apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ u.ξ*t))
  exact_mod_cast (show (R.roots \ S).card ≤ ⌈u.ξ^2*t⌉₊ by omega)

theorem Roots.neighbours (s : S ⊆ R.roots)
    (card : S.card = min t (R.roots.card - ⌈u.ξ^2*t⌉₊))
    (m : v ∈ H) (use : i ∈ u.usable G l t v)
    (a : l v + u.delay i ≤ q) (b : q ≤ l v + u.B i) :
    ((above G l v q).card:ℝ) ≤ (earlier G S v).card + u.τ*t + (t:ℝ)^(1-u.r i/10) +
      (u.ξ*t+⌈u.ξ^2*t⌉₊) := by
  let N := (upper l (q+u.H i) \ R.roots).filter (G.Adj v)
  have inc : above G l v q ⊆ earlier G S v ∪ u.test i G l v ∪ N ∪ (R.roots \ S) := by
    intro y n
    obtain ⟨e,g⟩ := mem_filter.mp n
    have low := mem_upper.mp e
    by_cases h : y ∈ R.roots
    · by_cases k : y ∈ S
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨k,g⟩)))
      exact mem_union_right _ (mem_sdiff.mpr ⟨h,k⟩)
    apply mem_union_left
    by_cases k : q + u.H i ≤ l y
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_upper.mpr k,h⟩,g⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g,by omega,by omega⟩))
  have h : (above G l v q).card ≤ (earlier G S v).card + (u.test i G l v).card +
      N.card + (R.roots \ S).card := by
    apply (card_le_card inc).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have cap : (N.card:ℝ) ≤ (t:ℝ)^(1-u.r i/10) := R.far v m
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add le_rfl (mem_filter.mp use).2) cap)
    (R.dropped s card))
  exact_mod_cast h

end
end AHC.Schedule
