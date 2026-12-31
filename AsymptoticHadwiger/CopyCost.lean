import AsymptoticHadwiger.CopyRequests
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {Q A : Names} {D : Images} {r : ℝ}

theorem copy_cost (big : 3000 ≤ z) (nr : 0 ≤ p.ρ) (rho : p.ρ ≤ z) (rank : (p.R:ℝ) ≤ z)
    (beta : 1/p.β ≤ z) (q : p.q * z^30 = 1) (h : p.θ * z^5 = 1) (small : p.θ ≤ 1)
    (lab : (P.card:ℝ) ≤ z^140) (len : (A.card:ℝ) ≤ z) (few : (2:ℝ)^A.card ≤ z)
    (test : p.q * State.cost p.q D ≤ ((P.card:ℝ)+1)*2^A.card * ((A.card+1) * (p.ρ+p.θ))) :
    lossBound p (p.β^2) D ≤ z^183 := by
  have one : 1 ≤ z := by linarith only [big]
  have pos : 0 < z := zero_lt_one.trans_le one
  have dup (a b : ℝ) (m : ℕ) (l : a ≤ z^m) (r : b ≤ z^m) : a+b ≤ z^(m+1) := by
    rw [pow_succ]
    linarith only [l,r,mul_le_mul_of_nonneg_left (show 2 ≤ z by linarith only [big])
      (by positivity : 0 ≤ z^m)]
  have ol := dup _ _ 140 lab (one_le_pow₀ one)
  have al := dup _ _ 1 (by simpa using len) (one_le_pow₀ one)
  have rl := dup p.ρ p.θ 1 (by simpa using rho) (small.trans (one_le_pow₀ one))
  have tl := mul_le_mul (mul_le_mul ol few (by positivity) (by positivity))
    (mul_le_mul al rl (add_nonneg nr p.ht) (by positivity))
    (mul_nonneg (by positivity) (add_nonneg nr p.ht)) (by positivity)
  have c := mul_le_mul_of_nonneg_right (test.trans tl) (by positivity : 0 ≤ z^30)
  rw [mul_right_comm p.q,q,one_mul] at c
  have l : p.β/(p.β^2) ≤ z^6 := by
    rw [show p.β/(p.β^2) = 1/p.β by have := p.hb; field_simp]
    exact beta.trans (le_self_pow₀ one (by decide))
  have ht : 0 < p.θ := lt_of_le_of_ne p.ht (fun e => by rw [← e,zero_mul] at h; norm_num at h)
  have r : (p.R:ℝ)/p.θ ≤ z^6 := by
    rw [div_le_iff₀ ht,show z^6 = z*z^5 by ring,mul_assoc,mul_comm (z^5),h,mul_one]
    exact rank
  have b := mul_le_mul (dup _ _ 6 l r) c (cost_nn p.hq _) (by positivity)
  apply b.trans
  rw [← pow_succ,← pow_add,← pow_add,← pow_add,← pow_add]

end
end AHC.State.Sample
