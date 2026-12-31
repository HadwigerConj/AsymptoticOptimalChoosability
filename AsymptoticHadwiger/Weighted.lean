import AsymptoticHadwiger.Distribution

/-! Root demands, forbidden sets and the finite dual estimate in Theorem 3. -/
namespace AHC
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each occurrence contributes to the cost, including repeated exclusions. -/
def cost (t : ℕ) (E : Multiset (Finset V)) : ℝ :=
  (E.map fun I => (t : ℝ) ^ (-(0.03 : ℝ) * (I.card - (1 : ℝ)))).sum

def Legal (G : SimpleGraph V) (E : Multiset (Finset V)) (I : Finset V) : Prop :=
  G.IsIndepSet ↑I ∧ ∀ J ∈ E, ¬ J ⊆ I

def demand (A : Finset V) (L : ℝ) (v : V) : ℝ := if v ∈ A then 1 else 1 / L

structure Cover (G : SimpleGraph V) (A : Finset V) (E : Multiset (Finset V))
    (L : ℝ) (μ : Finset V → ℝ) : Prop where
  nonneg : ∀ I, 0 ≤ μ I
  legal : ∀ I, μ I ≠ 0 → Legal G E I
  through : ∀ v, demand A L v ≤ marginal μ v

structure Dual (G : SimpleGraph V) (E : Multiset (Finset V)) (w : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ w v
  bound : ∀ I, Legal G E I → ∑ v ∈ I, w v ≤ 1

def objective (A : Finset V) (L : ℝ) (w : V → ℝ) : ℝ :=
  (∑ v ∈ univ \ A, w v) + L * ∑ v ∈ A, w v

theorem double_count (μ : Finset V → ℝ) (w : V → ℝ) :
    ∑ v, marginal μ v * w v = ∑ I, μ I * ∑ v ∈ I, w v := by
  simp only [marginal, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_sum]

theorem demand_sum (A : Finset V) {L : ℝ} (h : 0 < L) (w : V → ℝ) :
    L * ∑ v, demand A L v * w v = objective A L w := by
  unfold objective
  rw [← sum_sdiff (subset_univ A) (f := fun v => demand A L v * w v), mul_add, mul_sum,
    mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun v hv => ?_
    rw [demand, if_neg (mem_sdiff.mp hv).2]
    field_simp
  · exact sum_congr rfl fun v hv => by simp [demand,hv]

variable {G : SimpleGraph V} {A : Finset V} {E : Multiset (Finset V)}
  {L : ℝ} {μ : Finset V → ℝ} {w : V → ℝ}

/-- Every fractional cover bounds every dual weight, with no asymptotic loss. -/
theorem Cover.dual_bound (h : Cover G A E L μ) (pos : 0 < L) (d : Dual G E w) :
    objective A L w ≤ L * ∑ I, μ I := by
  rw [← demand_sum A pos w]
  apply mul_le_mul_of_nonneg_left _ pos.le
  calc
    _ ≤ ∑ v, marginal μ v * w v :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h.through v) (d.nonneg v)
    _ = _ := double_count μ w
    _ ≤ ∑ I, μ I := by
      refine sum_le_sum fun I _ => ?_
      by_cases z : μ I = 0
      · simp [z]
      · exact mul_le_of_le_one_right (h.nonneg I) (d.bound I (h.legal I z))

theorem objective_mono {a b : ℝ} (h : a ≤ b) (d : Dual G E w) :
    objective A a w ≤ objective A b w :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sum_nonneg fun v _ => d.nonneg v))

/-- The weighted input bounds, including a real power of the integer t. -/
structure Input (t : ℕ) (α : ℝ) (G : SimpleGraph V) (A : Finset V)
    (E : Multiset (Finset V)) : Prop where
  minor : HadAtMost G t
  clique : G.IsClique ↑A
  small : ((univ \ A).card : ℝ) ≤ (t : ℝ)^(1+α)
  sizes : ∀ I ∈ E, 2 ≤ I.card ∧ (I.card : ℝ) ≤ (t : ℝ)^(0.00001 : ℝ)
  total : cost t E ≤ 2 * (t + ((univ \ A).card : ℝ))

/-- The cover assertion of Theorem 3 on the small-order range with exponent α. -/
def UniformCover (L α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in Filter.atTop,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (A : Finset V) (E : Multiset (Finset V)), Input t α G A E →
      ∃ μ, Cover G A E L μ ∧ (∑ I, μ I) ≤ (1+ε)*t

/-- The transfer theorem uses root coefficient two, and permits at most one
root in each exclusion. -/
def TransferInput (L α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in Filter.atTop,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (A : Finset V) (E : Multiset (Finset V)), Input t α G A E →
      (∀ I ∈ E, (I ∩ A).card ≤ 1) →
      ∀ w, Dual G E w → objective A 2 w ≤ (L+ε)*t

theorem UniformCover.transferInput {α : ℝ} (h : UniformCover L α) (lo : 2 ≤ L) :
    TransferInput L α := by
  have pos : 0 < L := by linarith
  intro ε he
  filter_upwards [h (ε/L) (by positivity)] with t ht
  intro V _ _ G A E i _ w hw
  obtain ⟨μ,cover,bd⟩ := ht V G A E i
  calc
    _ ≤ objective A L w := objective_mono lo hw
    _ ≤ L * ∑ I, μ I := cover.dual_bound pos hw
    _ ≤ L * ((1+ε/L)*t) := mul_le_mul_of_nonneg_left bd pos.le
    _ = (L+ε)*t := by field_simp

end
end AHC
