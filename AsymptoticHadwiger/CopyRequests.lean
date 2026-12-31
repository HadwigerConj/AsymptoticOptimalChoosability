import AsymptoticHadwiger.PrescribedRows
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)
variable {Q A : Names} {D : Images} {r : ℝ}

theorem prescribed_of (tests : ∀ B ∈ requested A P, Row p d B → project B d.E ≤ D)
    (sub : insert v c.S ⊆ A) (k : K ⊆ ↑P) : c.prescribed v K D := by
  constructor
  · intro B m
    exact tests B (mem_union_left _ (mem_powerset.mpr (m.trans sub)))
  intro i m B t
  exact tests _ (mem_union_right _ (mem_image.mpr
    ⟨(i,B),mem_product.mpr ⟨k m,mem_powerset.mpr (t.trans ((subset_insert v _).trans sub))⟩,rfl⟩))

theorem projections_for (c' : ReturnCopy p d z δ L C J G cost)
    (ext : Extremal p F U d) (nr : 0 ≤ p.ρ)
    (sub : misses d c.S ∪ J ⊆ ↑P) (v : ℕ) :
    let A := insert v (c.S ∪ c'.S)
    ∃ D, Admissible p U D ∧ c.prescribed v (misses d c.S ∪ J) D ∧
      c'.prescribed v (misses d c.S ∪ J) D ∧
      p.q * State.cost p.q D ≤ ((P.card:ℝ)+1)*2^A.card * ((A.card+1) * (p.ρ+p.θ)) := by
  intro A
  obtain ⟨D,a,t,b⟩ := requested_projections ext A P nr
  exact ⟨D,a,c.prescribed_of t (insert_subset_insert _ subset_union_left) sub,
    c'.prescribed_of t (insert_subset_insert _ subset_union_right) sub,b⟩

end ReturnCopy
end
end AHC.State.Sample
