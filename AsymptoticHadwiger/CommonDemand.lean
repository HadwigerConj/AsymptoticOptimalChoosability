import AsymptoticHadwiger.RetainedMeets
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}


/-- The additive costs are the two projection losses, one name for v
and the incident marks. B is charged at the ordinary demand. -/
theorem common_demand (e : Extremal p F U d) (room : Room p) (pt : 0 < p.θ)
    (vo : v ∈ d.O) (lab : j ∈ d.A) (adj : d.G.Adj v j)
    (act : ∀ j ∈ d.A, d.G.Adj v j → j ∈ A) (bo : B ⊆ d.O) :
    value p d ≤ (A.card:ℝ) + B.card / p.L + (commonOutside d v j B).card +
      (1 + (incident d v).card + lossBound p p.β (project {v} d.E) +
        lossBound p p.β (project {j} d.E)) := by
  let R := project {v} d.E + project {j} d.E
  have ad : Admissible p U R := fun X m => (Multiset.mem_add.mp m).elim
    (admissible_project e.toValid {v} X) (admissible_project e.toValid {j} X)
  obtain ⟨μ,h⟩ := e.augmented ad
  obtain ⟨rows,s,r,b⟩ := h.retained e.toValid ad p.hb pt
  let D := conflicts d v A ∪ commonOutside d v j B
  have l := b.trans (h.hit s (D ∪ B) (fun Q m => retained_meets e room vo lab adj act (r Q m) B))
  have ub : ∑ i ∈ D ∪ B, due p d i ≤ ∑ i ∈ D, due p d i + ∑ i ∈ B, due p d i := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => (due_pos p d i).le))
  have bd : ∑ i ∈ D, due p d i ≤ (D.card:ℝ) := by
    have a (i) (_ : i ∈ D) : due p d i ≤ 1 := by
      unfold due
      split
      · exact le_rfl
      exact div_le_self zero_le_one (by linarith [p.hl])
    simpa using sum_le_sum a
  have bb : ∑ i ∈ B, due p d i = (B.card:ℝ) / p.L := by
    rw [sum_congr (s₂:=B) (f:=due p d) (g:=fun _ => 1/p.L) rfl
      (fun i m => if_neg (show i ∉ d.L from e.off (bo m))),sum_const,nsmul_eq_mul]
    ring
  have n : (D.card:ℝ) ≤ 1 + A.card + (incident d v).card + (commonOutside d v j B).card := by
    have u := card_union_le (conflicts d v A) (commonOutside d v j B)
    have q := card_insert_le v (A ∪ (incident d v).image Prod.fst)
    have g := card_union_le A ((incident d v).image Prod.fst)
    have z : ((incident d v).image Prod.fst).card ≤ (incident d v).card := card_image_le
    unfold D conflicts
    unfold conflicts at u
    exact_mod_cast (by omega : (insert v (A ∪ (incident d v).image Prod.fst) ∪
      commonOutside d v j B).card ≤ 1 + A.card + (incident d v).card + (commonOutside d v j B).card)
  unfold lossBound R at l
  rw [cost_add,mul_add] at l
  unfold lossBound
  linarith only [l,ub,bd,bb,n]

end
end AHC.State.Sample
