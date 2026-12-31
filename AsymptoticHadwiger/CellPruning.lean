import AsymptoticHadwiger.CellCuts

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable [DecidableEq V]

/-- Maximise the deleted set subject to a bound on its boundary.
If the set is small, any further failure of expansion enlarges it. -/
theorem maximal_cut (sub : E ⊆ H) (small : 3*E.card ≤ 2*H.card)
    (initial : cross G E (H \ E) ≤ p*E.card + a) :
    ∃ X ⊆ H, E ⊆ X ∧ 3*X.card ≤ 2*H.card ∧ cross G X (H \ X) ≤ p*X.card + a ∧
      (3*X.card ≤ H.card → Expands G (H \ X) p) := by
  let C := H.powerset.filter fun X =>
    E ⊆ X ∧ 3*X.card ≤ 2*H.card ∧ cross G X (H \ X) ≤ p*X.card + a
  have m : E ∈ C := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.rfl,small,initial⟩
  obtain ⟨X,g,maxX⟩ := exists_max_image C Finset.card ⟨E,m⟩
  obtain ⟨u,b,l,c⟩ := mem_filter.mp g
  have s := mem_powerset.mp u
  refine ⟨X,s,b,l,c,?_⟩
  intro h Y t k
  by_contra! bad
  have off : Disjoint X Y := disjoint_left.mpr fun _ j i => (mem_sdiff.mp (t i)).2 j
  have eq := card_union_of_disjoint off
  have hY : Y.Nonempty := by
    by_contra no
    simp [not_nonempty_iff_eq_empty.mp no,cross] at bad
  have bigger : X ∪ Y ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset s (t.trans sdiff_subset)),
      b.trans subset_union_left,?_,?_⟩
    · have := compl_card s
      omega
    rw [eq,Nat.cast_add]
    exact (cut_union G H t).trans (by linarith only [bad,c])
  have := maxX _ bigger
  have := card_pos.mpr hY
  omega

def Balanced (G : SimpleGraph V) (H : Finset V) (p : ℝ) :=
  ∃ X ⊆ H, H.card ≤ 3*X.card ∧ 3*X.card ≤ 2*H.card ∧ cross G X (H \ X) ≤ p*H.card

theorem cut_or_expand (G : SimpleGraph V) (H : Finset V) (pos : 0 ≤ p) :
    Balanced G H p ∨ ∃ X ⊆ H, 2*H.card ≤ 3*X.card ∧ Expands G X p := by
  obtain ⟨X,s,_,b,c,g⟩ := maximal_cut (G := G) (p := p) (a := 0) (empty_subset H)
    (by simp) (by simp [cross])
  rcases le_total H.card (3*X.card) with l|l
  · rw [add_zero] at c
    exact Or.inl ⟨X,s,l,b,c.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card s)) pos)⟩
  have := compl_card s
  exact Or.inr ⟨H \ X,sdiff_subset,by omega,g l⟩

theorem core (h : Expands G H p) (pos : 0 < p) (d : Bounded G H D)
    (s : E ⊆ H) (small : 3*E.card ≤ 2*H.card)
    (light : 12*D*E.card ≤ p*H.card) :
    ∃ X ⊆ H, E ⊆ X ∧ p*X.card ≤ 4*D*E.card ∧ 3*X.card ≤ H.card ∧
      Expands G (H \ X) (p/4) := by
  have start : cross G E (H \ E) ≤ p/4 * E.card + D*E.card :=
    (d.cut s sdiff_subset).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨X,u,a,b,c,g⟩ := maximal_cut s small start
  have l : p*X.card ≤ 4*D*E.card := by linarith only [h.two_thirds pos.le u b,c]
  have m : (3:ℝ)*X.card ≤ H.card := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [l,light]
  have k : 3*X.card ≤ H.card := by exact_mod_cast m
  exact ⟨X,u,a,l,k,g k⟩

end
end AHC.Cells
