import AsymptoticHadwiger.LocalKeep
import AsymptoticHadwiger.LocalSupport

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {r d n : ℕ}
  {v w u : V} {A : Finset (Finset V)} {S T : Finset (ℕ × Finset V)}
  {x y : ℕ × Finset V} {P Q : Finset V}

structure Partition (F : SimpleGraph V) (r d b : ℕ) (ζ : ℝ) where
  Index : Type
  dec : DecidableEq Index
  coins : Finset Index
  support : Index → Finset V
  nonempty : ∀ i ∈ coins, (support i).Nonempty
  p : Index → ℝ
  valid : Valid coins p
  outcome : Finset Index → V → Finset V
  parts : ∀ U ⊆ coins, Separated F r d (outcome U)
  determined : Determined F b coins support outcome
  survival : ∀ v, 1-ζ ≤ @prob Index dec coins p (fun U => (outcome U v).Nonempty)

/-- A weighted family suffices. At every vertex the weight of sets
containing the vertex must nearly match the weight of all nearby sets. -/
structure Weights (F : SimpleGraph V) (r d : ℕ) (ε : ℝ) (A : Finset (Finset V))
    (w : Finset V → ℝ) : Prop where
  nonempty : ∀ P ∈ A, P.Nonempty
  short : ∀ P ∈ A, Short F d P
  nn : ∀ P ∈ A, 0 ≤ w P
  large : ∀ v, 1 ≤ ∑ P ∈ through A v, w P
  ratio : ∀ v, (1-ε)*(∑ P ∈ near F r A v, w P) ≤ ∑ P ∈ through A v, w P

variable {ε ζ a : ℝ} {wgt : Finset V → ℝ}

omit [Fintype V] in
theorem Weights.scale (h : Weights F r d ε A wgt) (pos : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ε ∧ ∀ B ⊆ A, a*(∑ P ∈ B, wgt P) ≤ ε := by
  have u : 0 ≤ ∑ P ∈ A, wgt P := sum_nonneg h.nn
  let a := ε/(1+∑ P ∈ A, wgt P)
  have z : 0 < 1+∑ P ∈ A, wgt P := by positivity
  have p : 0 < a := div_pos pos z
  have e : a*(1+∑ P ∈ A, wgt P) = ε := div_mul_cancel₀ _ z.ne'
  refine ⟨a,p,by nlinarith only [e,p,u],?_⟩
  intro B b
  have l := sum_le_sum_of_subset_of_nonneg b (fun i m _ => h.nn i m)
  exact (mul_le_mul_of_nonneg_left (show (∑ P ∈ B, wgt P) ≤ 1+∑ P ∈ A, wgt P by
    linarith only [l]) p.le).trans e.le

theorem Weights.partition (h : Weights F r d ε A wgt)
    (pos : 0 < ε) (e : ε ≤ 1) (z : 3*ε ≤ ζ) :
    Nonempty (Partition F r d (d+r+d) ζ) := by
  obtain ⟨a,pa,ae,cap⟩ := h.scale pos
  obtain ⟨n,long⟩ := exists_pow_lt_of_lt_one pos (show 1-a < 1 by linarith only [pa])
  let p (P : Finset V) := a*wgt P
  have valid : Valid A p := by
    intro P m
    refine ⟨mul_nonneg pa.le (h.nn P m),?_⟩
    simpa only [sum_singleton] using (cap {P} (singleton_subset_iff.mpr m)).trans e
  refine ⟨⟨ℕ × Finset V,inferInstance,slots n A,Prod.snd,
    fun i m => h.nonempty _ (mem_slots.mp m).2,rate p,valid_slots valid,part F r A,
    fun S _ => separated h.short S r,locality h.short n r,?_⟩⟩
  intro v
  let B := near F r A v
  let δ := a * ∑ P ∈ B, wgt P
  have s : B ⊆ A := fun _ m => (mem_near.mp m).1
  have u : δ ≤ ε := cap _ s
  have l : a ≤ δ := by
    have b : through A v ⊆ B := through_sub
    exact le_mul_of_one_le_right pa.le ((h.large v).trans
      (sum_le_sum_of_subset_of_nonneg b fun _ m _ => h.nn _ (s m)))
  have lo : 0 ≤ 1-δ := sub_nonneg.mpr (u.trans e)
  have freq : ∑ P ∈ B, p P ≤ δ := (mul_sum _ _ _).symm.le
  have high : δ*(1-ε) ≤ ∑ P ∈ through A v, p P := by
    unfold p δ B
    rw [← mul_sum,mul_assoc,mul_comm _ (1-ε)]
    exact mul_le_mul_of_nonneg_left (h.ratio v) pa.le
  have tail := (pow_le_pow_left₀ lo (sub_le_sub_left l 1) n).trans long.le
  refine (sub_le_sub_left z 1).trans (keep valid s through_sub lo freq high tail u e _ ?_)
  intro S x m hwin
  exact (show Takes F r A S v x from ⟨(mem_filter.mp (mem_slots.mp m).2).2,hwin⟩).survive

end
end AHC.Local
