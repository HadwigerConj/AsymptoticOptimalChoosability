import AsymptoticHadwiger.Extremal
namespace AHC.State
open Finset AHC.Path
noncomputable section

variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

def due (p : Params) (d : Data) (x : ℕ) := if x ∈ d.L then (1:ℝ) else 1 / p.L

def value (p : Params) (d : Data) :=
  (∑ x ∈ d.L, d.w x) + (∑ x ∈ d.O, d.w x) / p.L

def masses (p : Params) (d : Data) : Set ℝ :=
  {s | ∃ μ : Names → ℝ,
    (∀ Q ∈ d.live.powerset, 0 ≤ μ Q) ∧
    (∀ Q ∈ d.live.powerset, μ Q ≠ 0 → Row p d Q) ∧
    (∀ x ∈ d.live, due p d x ≤ ∑ Q ∈ d.live.powerset, if x ∈ Q then μ Q else 0) ∧
    ∑ Q ∈ d.live.powerset, μ Q = s}

theorem Valid.singleton (v : Valid p F U d) {x : ℕ} (hx : x ∈ d.live) :
    Row p d {x} := by
  refine ⟨singleton_subset_iff.mpr hx,?_,?_,?_,?_⟩
  · intro i hi _ j hj _ e
    exact e.ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)
  · intro i hi l j hj r e
    exact (v.actual _ l _ r e).ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)
  · intro e he i j
    exact (v.marks e he).2.2.1 ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)
  · intro T sub big
    have c := card_le_card sub
    rw [card_singleton] at c
    omega

theorem Valid.feasible (v : Valid p F U d) : (masses p d).Nonempty := by
  let μ := fun Q : Names => if Q.card = 1 then (1:ℝ) else 0
  have nn (Q) : 0 ≤ μ Q := by unfold μ; split <;> norm_num
  refine ⟨_,μ,fun Q _ => nn Q,?_,?_,rfl⟩
  · intro Q hQ nz
    have c : Q.card = 1 := by
      by_contra n
      exact nz (if_neg n)
    obtain ⟨x,rfl⟩ := card_eq_one.mp c
    exact v.singleton (singleton_subset_iff.mp (mem_powerset.mp hQ))
  · intro x hx
    have mem := mem_powerset.mpr (singleton_subset_iff.mpr hx)
    apply le_trans _ (single_le_sum (f := fun Q => if x ∈ Q then μ Q else 0)
      (fun Q _ => by split; exact nn Q; exact le_rfl) mem)
    simp only [μ,card_singleton,mem_singleton,if_true]
    unfold due
    split
    · exact le_rfl
    · exact div_le_self zero_le_one (by linarith [p.hl])

theorem Valid.weak_duality (v : Valid p F U d) : value p d ≤ sInf (masses p d) := by
  apply le_csInf v.feasible
  rintro _ ⟨μ,nn,rows,cover,rfl⟩
  calc
    _ = ∑ x ∈ d.live, due p d x * d.w x := by
      unfold Data.live value
      rw [union_comm,sum_union v.disj.symm]
      congr 1
      · exact sum_congr rfl fun i hi => by simp [due,hi]
      · rw [div_eq_mul_inv,sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [due,if_neg (disjoint_left.mp v.disj hi),div_eq_mul_inv,one_mul,mul_comm]
    _ ≤ ∑ x ∈ d.live, (∑ Q ∈ d.live.powerset, if x ∈ Q then μ Q else 0) * d.w x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (cover x hx) (v.nn _ hx)
    _ = ∑ Q ∈ d.live.powerset, μ Q * ∑ x ∈ Q, d.w x := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun Q hQ => ?_
      simp only [ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hQ),mul_sum]
    _ ≤ _ := by
      refine sum_le_sum fun Q hQ => ?_
      by_cases z : μ Q = 0
      · simp [z]
      exact mul_le_of_le_one_right (nn _ hQ) (v.dual _ (rows _ hQ z))

def primalScore (p : Params) (U : Names) (d : Data) :=
  sInf (masses p d) + p.β * (2 * (U.card : ℝ) - d.live.card - d.O.card - cost p.q d.E) +
  2 * d.cert.card - p.ξ * d.marks.card - p.τ * d.A.card

/-- Start with the paper's maximum for covering mass and its optimal dual.
Weak duality suffices for every competing state. -/
theorem Valid.extremal (v : Valid p F U d) (minor : HadAtMost F p.t)
    (optimal : value p d = sInf (masses p d))
    (maximum : ∀ e, Valid p F U e → primalScore p U e ≤ primalScore p U d) :
    Extremal p F U d := by
  refine ⟨v,minor,?_⟩
  intro e ve
  have bound := maximum e ve
  unfold primalScore at bound
  rw [← optimal] at bound
  unfold score
  have weak := ve.weak_duality
  unfold value at weak bound
  linarith only [bound,weak]

end
end AHC.State
