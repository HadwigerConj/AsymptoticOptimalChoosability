import AsymptoticHadwiger.ReachedHeavy
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {pieces : Finset Names} {loss : Names}


theorem SamplingSpace.omitted (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (sample : Sampled d p.q (z^120) P) (few : (2:ℝ)^(P.card+2) ≤ z)
    (total : (loss.card:ℝ) ≤ z^995) (v : ℕ) :
    ((omissions d p.q (z^120) P loss v).card:ℝ) ≤ z^996 := by
  have h : (omissions d p.q (z^120) P loss v).card ≤
      loss.card + (failed d p.q (z^120) P).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  linarith only [space.failed_le vld sample few,total,power_large space.large (by decide : 0 < 995),
    pow_le_pow_right₀ (by linarith only [space.large] : 1 ≤ z) (by decide : 400 ≤ 995),
    power_gap space.large (by decide : 995 < 996) (by norm_num : (3:ℝ) ≤ 3000)]

theorem SamplingSpace.price (space : SamplingSpace p U z)
    (qt : p.q = (z^30)⁻¹) (th : p.θ = (z^5)⁻¹)
    (count : D.card ≤ 2) (small : ∀ S ∈ D, (S.card:ℝ) ≤ z) :
    ∑ S ∈ D, S.card * (p.ρ + p.θ) ≤ p.q*z^50 := by
  have one : 1 ≤ z := by linarith only [space.large]
  have nz : 0 < z := zero_lt_one.trans_le one
  have u : p.θ ≤ z := by
    rw [th]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ one)).trans one
  have n : 0 ≤ p.θ := by rw [th]; positivity
  have a := space.nonneg
  have b := space.rho
  calc
    _ ≤ ∑ _S ∈ D, z * (z+z) := by
      apply sum_le_sum
      intro S m
      exact mul_le_mul (small S m) (add_le_add b u) (by positivity) nz.le
    _ ≤ 2 * (z * (z+z)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = 4*z^2 := by ring
    _ ≤ z^20 := power_gap space.large (by decide) (by norm_num)
    _ = _ := by
      rw [qt,show z^50 = z^30 * z^20 by rw [← pow_add]]
      exact (inv_mul_cancel_left₀ (by positivity : z^30 ≠ 0) _).symm

set_option maxRecDepth 4096 in
theorem SamplingSpace.budget (space : SamplingSpace p U z)
    (th : p.θ = (z^5)⁻¹) (om : (Z.card:ℝ) ≤ z^996) :
    Z.card + (p.R*z^50)/(p.θ/2) + ((z^300+1)^2 + (z^120 * (p.R * p.ρ))^2) ≤ z^999 := by
  have one : 1 ≤ z := by linarith only [space.large]
  have nz : 0 < z := zero_lt_one.trans_le one
  have price : (p.R*z^50)/(p.θ/2) ≤ 2*z^56 := by
    rw [th,div_div_eq_mul_div,div_inv_eq_mul]
    calc
      _ ≤ z*z^50*2*z^5 := by have := space.rank; gcongr
      _ = _ := by ring
  have count : (z^300+1)^2 ≤ 4*z^600 := by
    calc
      _ ≤ (z^300+z^300)^2 := by gcongr; exact one_le_pow₀ one
      _ = _ := by ring
  have cost : (z^120 * (p.R * p.ρ))^2 ≤ z^244 := by
    have a := space.rank
    have b := space.nonneg
    have c := space.rho
    calc
      _ ≤ (z^120 * (z*z))^2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul a c b nz.le) (by positivity)) _
      _ = _ := by ring
  linarith only [om,price,count,cost,pow_le_pow_right₀ one (by decide : 56 ≤ 996),
    pow_le_pow_right₀ one (by decide : 600 ≤ 996),pow_le_pow_right₀ one (by decide : 244 ≤ 996),
    power_gap space.large (by decide : 996 < 999) (by norm_num : (8:ℝ) ≤ 3000)]
end
end AHC.State.Sample
