import AsymptoticHadwiger.Survivors
namespace AHC.Coin
open Finset Real
noncomputable section
variable {α β : Type} {A : Finset α} {k : α → ℝ} {U : α → Finset ℕ} {V : Finset ℕ}
  {F : Finset β} {W : β → Finset ℕ} {b : β → ℝ} {τ d l q : ℝ} {r : ℕ}

theorem Family.influence_le (f : Family F W b V r l q) (nt : 0 ≤ τ) (nq : 0 ≤ q)
    {j : α} (rank : (U j).card ≤ r) :
    influence F W b τ U j ≤ (r:ℝ) * (q * exp (r*τ)) := by
  have z := hazard_any (f.adjusted_nn τ) (U j) (fun v i => v ∈ W i)
  unfold influence
  refine le_trans (hazard_mono (f.adjusted_nn τ) ?_) (z.trans ?_)
  · rintro i _ ⟨v,m,n⟩
    exact ⟨v,n,m⟩
  refine le_trans (sum_le_sum (g := fun _ => q * exp (r*τ)) ?_) ?_
  · intro v _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (f.localMass v) (exp_pos _).le)
    unfold hazard
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mul_right_comm (b i)]
    exact mul_le_mul_of_nonneg_right (f.adjusted_le nt i hi) (flag_nn _)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rank) (by positivity)

theorem Family.cost (f : Family F W b V r l q) (h : Rates A k U V τ d) (nt : 0 ≤ τ) :
    ∑ j ∈ A, select k j * influence F W b τ U j ≤
      l * exp (r*τ) * (r * τ) := by
  have eq : ∑ j ∈ A, k j * influence F W b τ U j =
      ∑ i ∈ F, adjusted W b τ i * hazard A k (hit U (W i)) := by
    simp only [influence,hazard,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine le_trans (sum_le_sum (g := fun j => k j * influence F W b τ U j) ?_) ?_
  · intro j _
    exact mul_le_mul_of_nonneg_right (select_le k j)
      (sum_nonneg fun i hi => mul_nonneg (f.adjusted_nn τ i hi) (flag_nn _))
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right f.mass (exp_pos _).le) (by positivity : (0:ℝ) ≤ r*τ))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hh := (h.upper (f.sub i hi)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (f.rank i hi)) nt)
  exact (mul_le_mul_of_nonneg_left hh (f.adjusted_nn τ i hi)).trans
    (mul_le_mul_of_nonneg_right (f.adjusted_le nt i hi) (by positivity))

theorem Family.tail [DecidableEq α] (f : Family F W b V r l q) (h : Rates A k U V τ d)
    (nt : 0 ≤ τ) (nd : 0 ≤ d) (nq : 0 ≤ q) (rank : ∀ j ∈ A, (U j).card ≤ r)
    {u a L : ℝ} (nu : 0 ≤ u) (small : u * (r * (q * exp (r*τ))) ≤ 1)
    (mean : l * exp ((r:ℝ)^2 * d) + a ≤ L) :
    prob A (select k) (fun S => L < survivors F W b τ U S) ≤
      exp (u^2 * (r * (q * exp (r*τ))) * (l * exp (r*τ) * (r * τ)) - u*a) :=
  tail_bound (valid_select h.nn) (f.changes A) nu (by positivity)
    (fun j hj => f.influence_le nt nq (rank j hj)) small (f.cost h nt)
    ((add_le_add_left (f.mean h nd) a).trans mean)
end
end AHC.Coin
