import AsymptoticHadwiger.CellDivision
import AsymptoticHadwiger.CellRegion

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real Local
variable [DecidableEq V] [Fintype V]

theorem Scale.divide_region (h : Scale t z) (minor : HadAtMost G t)
    (degree : Bounded G H (t*z)) (region : log H.card < z/64) :
    ∃ c, Small H c (t*z^100) ∧ cost G H c ≤ t/z*H.card := by
  have u := h.positive
  have p := h.pos
  have cut (S : Finset V) (s : S ⊆ H) (big : t*z^100 < S.card) :
      Balanced G S (t/z^2) := by
    have v : 0 < (S.card:ℝ) := lt_trans (by positivity) big
    exact h.cut minor (degree.sub s) big
      ((log_le_log v (Nat.cast_le.mpr (card_le_card s))).trans_lt region)
  obtain ⟨c,f,b⟩ := divide G H (by positivity) (by positivity) cut
  refine ⟨c,f,b.trans ?_⟩
  have l : 6*log H.card ≤ z := by linarith only [region,u]
  have m := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (H.card:ℝ))
  field_simp
  linarith only [m]

/-- In each subset of a short region the same bound holds with
the cost charged only to the vertices of that subset. -/
theorem Scale.subsets {K : ℝ} (h : Scale t z) (minor : HadAtMost G t)
    (degrees : Bounded G univ (t*z)) (short : Short G r H) (diam : (r:ℝ) ≤ K*log t)
    (small : 3*(K*log t)*log t < z/64) (s : S ⊆ H) :
    ∃ c, Small S c (t*z^100) ∧ cost G S c ≤ t/z*S.card := by
  have d : Short G r S := fun x m y b => short _ (s m) _ (s b)
  exact h.divide_region minor (degrees.sub (subset_univ S)) ((h.order degrees d).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left diam (by norm_num))
      (log_natCast_nonneg _)) small))

end
end AHC.Cells
