import AsymptoticHadwiger.RowRounding
import AsymptoticHadwiger.FamilyProjection
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



/-- Plain rows on A and rows that use one further label in K. -/
def requested (A K : Names) :=
  A.powerset ∪ (K ×ˢ A.powerset).image fun t => insert t.1 t.2

theorem requested_size (A K : Names) :
    (requested A K).card ≤ (K.card+1)*2^A.card := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left card_image_le _).trans
  rw [card_product,card_powerset,add_mul,one_mul,add_comm]

theorem requested_length {A K : Names} (h : S ∈ requested A K) :
    S.card ≤ A.card + 1 := by
  rcases mem_union.mp h with b|b
  · exact (card_le_card (mem_powerset.mp b)).trans (Nat.le_add_right _ _)
  obtain ⟨⟨i,P⟩,m,rfl⟩ := mem_image.mp b
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_le_card (mem_powerset.mp (mem_product.mp m).2)) _)

theorem requested_projections (ext : Extremal p F U d) (A K : Names) (nr : 0 ≤ p.ρ) :
    ∃ D, Admissible p U D ∧ (∀ B ∈ requested A K, Row p d B → project B d.E ≤ D) ∧
      p.q * State.cost p.q D ≤ ((K.card:ℝ)+1)*2^A.card * ((A.card+1) * (p.ρ+p.θ)) := by
  let E := (requested A K).filter (Row p d)
  obtain ⟨D,ad,all,sz⟩ := projections (C:=E) ext
    (fun B m => ⟨(mem_filter.mp m).2.sub,(mem_filter.mp m).2.pass⟩)
  refine ⟨D,ad,fun B m h => all _ (mem_filter.mpr ⟨m,h⟩),sz.trans ?_⟩
  have n := add_nonneg nr p.ht
  have bound (S) (m : S ∈ E) :
      S.card * (p.ρ+p.θ) ≤ ((A.card:ℝ)+1)*(p.ρ+p.θ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast requested_length (mem_filter.mp m).1) n
  have e := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) n)
  exact_mod_cast (card_filter_le _ _).trans (requested_size A K)

end
end AHC.State.Sample
