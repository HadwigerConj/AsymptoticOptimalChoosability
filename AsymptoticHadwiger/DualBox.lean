import AsymptoticHadwiger.RowCover
import Mathlib.Analysis.Convex.Topology

/-! Optimisation of the dual weights for each fixed family of rows. -/
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

def rows (p : Params) (d : Data) : Finset Names := by
  classical
  exact d.live.powerset.filter (Row p d)

theorem in_rows {Q : Names} : Q ∈ rows p d ↔ Row p d Q := by
  classical
  simp only [rows,mem_filter,mem_powerset]
  exact ⟨And.right,fun r => ⟨r.sub,r⟩⟩

def dualBox (R : Finset Names) : Set (ℕ → ℝ) :=
  Set.Icc 0 1 ∩ {w | ∀ Q ∈ R, ∑ v ∈ Q, w v ≤ 1}

def gain (p : Params) (O L : Names) (w : ℕ → ℝ) :=
  (∑ v ∈ L, w v) + (∑ v ∈ O, w v) / p.L

theorem max_gain (p : Params) (O L : Names) (R : Finset Names) :
    ∃ w ∈ dualBox R, IsMaxOn (gain p O L) (dualBox R) w := by
  have eq : dualBox R = Set.Icc 0 1 ∩
      ⋂ Q ∈ R, {w : ℕ → ℝ | ∑ v ∈ Q, w v ≤ 1} := by
    ext w
    simp [dualBox]
  have cp : IsCompact (dualBox R) := by
    rw [eq]
    apply isCompact_Icc.inter_right
    apply isClosed_biInter
    intro Q _
    exact isClosed_le (continuous_finsetSum Q (fun i _ => continuous_apply i)) continuous_const
  have ne : (dualBox R).Nonempty :=
    ⟨0,⟨le_rfl,fun _ => zero_le_one⟩,fun Q _ => by simp⟩
  have cont : Continuous (gain p O L) :=
    (continuous_finsetSum L fun i _ => continuous_apply i).add
      ((continuous_finsetSum O fun i _ => continuous_apply i).div_const _)
  exact cp.exists_isMaxOn ne cont.continuousOn

def best (p : Params) (O L : Names) (R : Finset Names) :=
  (max_gain p O L R).choose

def optimise (p : Params) (d : Data) : Data :=
  {d with w := best p d.O d.L (rows p d)}

theorem Valid.live_sub (v : Valid p F U d) : d.live ⊆ U := by
  obtain ⟨b⟩ := v.model
  exact fun x hx => b.sub _ hx (b.name x hx)

theorem Valid.le_one (v : Valid p F U d) (x) (hx : x ∈ d.live) : d.w x ≤ 1 := by
  simpa using v.dual _ (v.singleton hx)

theorem Valid.optimise (v : Valid p F U d) : Valid p F U (State.optimise p d) := by
  have h := (max_gain p d.O d.L (rows p d)).choose_spec.1
  exact ⟨v.model,v.disj,v.active,v.symm,v.actual,v.clique,v.sparse,v.marks,v.cert,v.images,
    fun i _ => h.1.1 i, fun Q r => h.2 Q (in_rows.mpr ⟨r.sub,r.edge,r.label,r.mark,r.pass⟩)⟩

theorem Valid.gain_bound (v : Valid p F U d) (w : ℕ → ℝ) (n : ∀ i ∈ d.live, 0 ≤ w i)
    (b : ∀ Q, Row p d Q → ∑ i ∈ Q, w i ≤ 1) :
    gain p d.O d.L w ≤ gain p d.O d.L (State.optimise p d).w := by
  let f (x : ℕ) := if x ∈ d.live then w x else 0
  have same (S : Names) (sub : S ⊆ d.live) : ∑ x ∈ S, f x = ∑ x ∈ S, w x :=
    sum_congr rfl fun x hx => if_pos (sub hx)
  have ok : f ∈ dualBox (rows p d) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x
      change 0 ≤ f x
      unfold f
      split
      · exact n _ (by assumption)
      · exact le_rfl
    · intro x
      change f x ≤ 1
      unfold f
      split
      · simpa using b _ (v.singleton (x := x) (by assumption))
      · exact zero_le_one
    · intro Q h
      rw [same Q (in_rows.mp h).sub]
      exact b Q (in_rows.mp h)
  have le : gain p d.O d.L f ≤ gain p d.O d.L (State.optimise p d).w :=
    (max_gain p d.O d.L (rows p d)).choose_spec.2 ok
  unfold gain at le
  rw [same d.L subset_union_right,same d.O subset_union_left] at le
  exact le

theorem Valid.improve (v : Valid p F U d) :
    score p U d ≤ score p U (State.optimise p d) := by
  have le := v.gain_bound d.w v.nn v.dual
  unfold gain at le
  unfold score
  exact sub_le_sub (sub_le_sub (add_le_add (add_le_add le le_rfl) le_rfl) le_rfl) le_rfl

end
end AHC.State
