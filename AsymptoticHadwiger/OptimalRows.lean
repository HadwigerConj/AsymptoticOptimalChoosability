import AsymptoticHadwiger.FiniteMass

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}


structure ExactRows (p : Params) (d : Data) (μ : Names → ℝ) : Prop where
  nn : ∀ Q ∈ d.live.powerset, 0 ≤ μ Q
  support : ∀ Q ∈ d.live.powerset, μ Q ≠ 0 → Row p d Q
  total : (∑ Q ∈ d.live.powerset, μ Q) = value p d
  marginal : ∀ x ∈ d.live, (∑ Q ∈ d.live.powerset, if x ∈ Q then μ Q else 0) = due p d x

def Optimal (p : Params) (d : Data) : Prop :=
  ∀ w : ℕ → ℝ, (∀ i ∈ d.live, 0 ≤ w i) → (∀ Q, Row p d Q → ∑ i ∈ Q, w i ≤ 1) →
    gain p d.O d.L w ≤ value p d

theorem Valid.sum_due (v : Valid p F U d) (w : ℕ → ℝ) :
    ∑ x ∈ d.live, due p d x * w x = gain p d.O d.L w := by
  unfold Data.live gain
  rw [union_comm,sum_union v.disj.symm]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [due,hi]
  · rw [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [due,if_neg (disjoint_left.mp v.disj hi),div_eq_mul_inv,one_mul,mul_comm]

theorem Valid.reweight (v : Valid p F U d) {w : ℕ → ℝ}
    (n : ∀ i ∈ d.live, 0 ≤ w i) (b : ∀ Q, Row p d Q → ∑ i ∈ Q, w i ≤ 1) :
    Valid p F U {d with w := w} :=
  ⟨v.model,v.disj,v.active,v.symm,v.actual,v.clique,v.sparse,v.marks,v.cert,v.images,
    n,fun _ r => b _ ⟨r.sub,r.edge,r.label,r.mark,r.pass⟩⟩

theorem Extremal.optimal (h : Extremal p F U d) : Optimal p d := by
  intro w n b
  have z := h.maximum _ (h.reweight n b)
  simp only [score,Data.live] at z
  unfold value gain
  linarith only [z]

theorem Valid.optimised (v : Valid p F U d) : Optimal p (State.optimise p d) := by
  intro w n b
  exact v.gain_bound w n (fun Q r => b Q ⟨r.sub,r.edge,r.label,r.mark,r.pass⟩)

theorem row_empty (p : Params) (d : Data) : Row p d ∅ := by
  refine ⟨empty_subset _,by simp,by simp,by simp,?_⟩
  intro T s big
  simp [subset_empty.mp s] at big

theorem Row.down {Q I : Names} (r : Row p d Q) (s : I ⊆ Q) : Row p d I :=
  ⟨s.trans r.sub,fun i h o j k => r.edge i (s h) o j (s k),
    fun i h l j k => r.label i (s h) l j (s k),
    fun e m i j => r.mark e m (s i) (s j), r.pass.mono s⟩

theorem due_pos (p : Params) (d : Data) (x : ℕ) : 0 < due p d x := by
  have : 0 < p.L := by linarith [p.hl]
  unfold due
  split <;> positivity

theorem Valid.exact_rows (v : Valid p F U d) (opt : Optimal p d) : ∃ μ, ExactRows p d μ := by
  have test (w : ℕ → ℝ) (n : ∀ x ∈ d.live, 0 ≤ w x)
      (b : ∀ I, I ⊆ d.live → Row p d I → ∑ x ∈ I, w x ≤ 1) :
      ∑ x ∈ d.live, due p d x * w x ≤ value p d := by
    rw [v.sum_due]
    exact opt _ n (fun _ r => b _ r.sub r)
  rcases d.live.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · have zero : value p d = 0 := by
      change gain p d.O d.L d.w = 0
      rw [← v.sum_due,empty,sum_empty]
    exact ⟨fun _ => 0,fun _ _ => le_rfl,by simp,by simp [zero],by simp [empty]⟩
  have pos : 0 < value p d := by
    let w := fun y : ℕ => if y = x then (1:ℝ) else 0
    have z := test w (fun _ _ => by unfold w; split <;> simp)
      (by intro Q _ _; simp [w]; split <;> simp)
    simpa [w,hx] using lt_of_lt_of_le
      (show 0 < ∑ i ∈ d.live, due p d i * w i by simpa [w,hx] using due_pos p d x) z
  obtain ⟨μ,n,r,t,m⟩ := finite_mass pos (fun i _ => (due_pos p d i).le)
    (row_empty p d) (fun _ r _ s => r.down s) test
  exact ⟨μ,n,r,t,m⟩

theorem Valid.strong_duality (v : Valid p F U d) (opt : Optimal p d) :
    value p d = sInf (masses p d) := by
  obtain ⟨μ,r⟩ := v.exact_rows opt
  have att : value p d ∈ masses p d :=
    ⟨μ,r.nn,r.support,fun i hi => (r.marginal i hi).ge,r.total⟩
  refine v.weak_duality.antisymm (csInf_le ⟨0,?_⟩ att)
  rintro _ ⟨m,n,_,_,rfl⟩
  exact sum_nonneg n

end
end AHC.State
