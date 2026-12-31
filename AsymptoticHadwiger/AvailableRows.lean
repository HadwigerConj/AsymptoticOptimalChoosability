import AsymptoticHadwiger.ManyCandidates
import AsymptoticHadwiger.CommonDemand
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

/-- For each candidate it suffices to reserve enough demand for an
arbitrary set X of z^990 additional forbidden vertices. -/
theorem available (c' : ReturnCopy p d z δ L C J G cost) {D : Images} {r : ℝ}
    (ext : Extremal p F U d) (hr : 0 < r) (ht : 0 < p.θ)
    (ad : Admissible p U D) (bad : Names)
    (mass : lossBound p r D + (∑ i ∈ bad, due p d i) + z^990 < value p d)
    (take : ∀ Q, Retained p d D r Q → Disjoint Q bad →
      ∃ B ⊆ Q ∩ d.O, c.commonRow c' v B) :
    c.ManyRows c' v := by
  obtain ⟨μ,h⟩ := ext.augmented ad
  obtain ⟨rows,s,ret,b⟩ := h.retained ext.toValid ad hr ht
  intro X o small
  have miss : ∃ Q ∈ rows, Disjoint Q (bad ∪ X) := by
    by_contra! t
    have a := b.trans (h.hit s (bad ∪ X) fun Q m => not_disjoint_iff_nonempty_inter.mp (t Q m))
    have ub : (∑ i ∈ bad ∪ X, due p d i) ≤
        (∑ i ∈ bad, due p d i) + ∑ i ∈ X, due p d i := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => (due_pos p d i).le)
    have cost : ∑ i ∈ X, due p d i ≤ (X.card:ℝ) := by
      have l (i) (m : i ∈ X) : due p d i ≤ 1 := by
        rw [due,if_neg (ext.off (o m))]
        exact div_le_self zero_le_one (by linarith [p.hl])
      simpa using sum_le_sum l
    linarith only [a,ub,cost,small,mass]
  obtain ⟨Q,m,dq⟩ := miss
  obtain ⟨B,e,j⟩ := take Q (ret _ m) (dq.mono_right subset_union_left)
  refine ⟨B,fun t k => ?_,j⟩
  obtain ⟨q,t⟩ := mem_inter.mp (e k)
  exact mem_sdiff.mpr ⟨t,disjoint_left.mp (dq.mono_right subset_union_right) q⟩

end ReturnCopy
end
end AHC.State.Sample
