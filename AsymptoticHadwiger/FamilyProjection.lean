import AsymptoticHadwiger.FamilyCut
import AsymptoticHadwiger.CertificateCost
namespace AHC.State
open Finset
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {H W S T I J P Y Z : Names} {x y i j : ℕ} {q a b z : ℝ}
  {G : SimpleGraph ℕ} {f : ℕ → ℕ}
variable {R : Images} {C : Finset Names} {Q : Names}


theorem projections (v : Extremal p F U d)
    (tests : ∀ S ∈ C, S ⊆ d.live ∧ Pass p.q p.θ d.E S) :
    ∃ R, Admissible p U R ∧ (∀ S ∈ C, project S d.E ≤ R) ∧
      p.q * cost p.q R ≤ ∑ S ∈ C, S.card * (p.ρ + p.θ) := by
  induction C using Finset.induction_on with
  | empty => exact ⟨0,by simp [Admissible],by simp,by simp [cost]⟩
  | insert S C n ih =>
    obtain ⟨R,ad,all,b⟩ := ih (fun P m => tests P (mem_insert_of_mem m))
    have h := tests S (mem_insert_self _ _)
    refine ⟨project S d.E + R,?_,?_,?_⟩
    · intro J m
      exact (Multiset.mem_add.mp m).elim (admissible_project v.toValid S J) (ad J)
    · intro P m
      rcases mem_insert.mp m with rfl|t
      · exact le_self_add
      exact (all P t).trans le_add_self
    rw [cost_add,mul_add,sum_insert n]
    exact add_le_add (v.project_cost h.1 h.2) b

def lightRows (p : Params) (R : Images) (W : Names) :=
  W.filter fun x => incidence p.q x R ≤ p.θ/2

theorem discarded (ad : Admissible p U R) (W : Names) :
    ((W \ lightRows p R W).card:ℝ)*(p.θ/2) ≤ p.R * cost p.q R := by
  let S := W \ lightRows p R W
  have b (x) (m : x ∈ S) : p.θ/2 ≤ incidence p.q x R := by
    obtain ⟨h,n⟩ := mem_sdiff.mp m
    exact le_of_not_ge fun t => n (mem_filter.mpr ⟨h,t⟩)
  have u := sum_le_sum b
  rw [sum_const,nsmul_eq_mul] at u
  exact u.trans (total_incidence p S R (fun J m => (ad J m).2))

theorem pair_test (pass : Pass p.q p.θ (d.E + keep R) Q)
    (test : Pass p.q p.θ d.E S) (sub : project S d.E ≤ R)
    (mx : x ∈ Q) (my : y ∈ Q) (a : x ∈ lightRows p R W) (b : y ∈ lightRows p R W)
    (ne : x ≠ y) : Pass p.q p.θ d.E (S ∪ {x,y}) := by
  have t : {x,y} ⊆ Q := insert_subset mx (singleton_subset_iff.mpr my)
  refine (pass.mono t).insert_set p.hq p.one p.ht test sub ?_
  rw [loadOn,sum_insert (by simpa using ne),sum_singleton]
  linarith only [(mem_filter.mp a).2,(mem_filter.mp b).2]
end
end AHC.State
