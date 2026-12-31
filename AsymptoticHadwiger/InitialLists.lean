import AsymptoticHadwiger.WindowAverage
import AsymptoticHadwiger.CellRates

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

variable {L ω n e : ℝ}

theorem stationary_low : (1-u.ε)*u.φ i ≤ u.stationary i := by
  have p := u.positive
  have m := u.mean_pos
  have big : 100 ≤ u.ε*u.mean := (div_le_iff₀' p).mp
    ((show 100/u.ε ≤ (u.J:ℝ) from Nat.le_ceil _).trans u.mean_lower)
  rw [stationary,le_div_iff₀ (by positivity),scaleProb]
  have b : (1-u.ε)*(u.mean+2) ≤ u.mean := by linarith only [big,p]
  linarith only [mul_le_mul_of_nonneg_left b (u.φ_pos i).le]

theorem omega_small (h : ω ≤ u.τ*u.φ i/10^4) : ω ≤ u.ε*u.φ i := by
  have a : u.τ ≤ u.ξ := by
    simpa only [τ,pow_one] using pow_le_pow_of_le_one u.pos.le
      (by linarith only [u.small] : u.ξ ≤ 1) (by decide : 1 ≤ 50)
  unfold ε
  linarith only [h,mul_le_mul_of_nonneg_right a (u.φ_pos i).le,mul_pos u.pos (u.φ_pos i)]

def listSize (L : ℝ) (t : ℕ) := ⌊(L+1000*u.ξ)*t⌋₊

theorem list_bounds (lo : 1 ≤ L) (hi : L ≤ 11/5) (t : ℕ) :
    t ≤ u.listSize L t ∧ u.listSize L t ≤ 3*t := by
  have a := u.pos
  have b : 1 ≤ L+1000*u.ξ := by linarith only [lo,a]
  have c : L+1000*u.ξ ≤ 3 := by linarith only [hi,u.small]
  have z := Nat.cast_nonneg (α := ℝ) t
  refine ⟨Nat.le_floor (le_mul_of_one_le_left z b),?_⟩
  have h : (u.listSize L t:ℝ) ≤ (L+1000*u.ξ)*t :=
    Nat.floor_le (mul_nonneg (zero_le_one.trans b) z)
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right c z)

theorem initial_lists (lo : 1 ≤ L) (hi : L ≤ 11/5) (big : 1 ≤ u.ε*t)
    (o : ω ≤ u.τ*u.φ i/10^4) (size : n ≤ (1+u.ξ)*t) (error : e ≤ u.ε*u.φ i*t) :
    ((L+600*u.ξ)*t-n)*u.φ i ≤
      (u.stationary i-ω)*u.listSize L t - (1+5*u.ε)*u.φ i*n - 5*ω*t - e := by
  have t0 := Nat.cast_nonneg (α:=ℝ) t
  have k0 := Nat.cast_nonneg (α:=ℝ) (u.listSize L t)
  have cap : (u.listSize L t:ℝ) ≤ 3*t := by exact_mod_cast (u.list_bounds lo hi t).2
  have p := u.φ_pos i
  have a := u.positive
  have w := u.omega_small i o
  have kt : (L+1000*u.ξ)*t ≤ (u.listSize L t:ℝ)+u.ε*t :=
    le_trans (Nat.lt_floor_add_one _).le (add_le_add le_rfl big)
  have nt : n ≤ 2*t := size.trans
    (mul_le_mul_of_nonneg_right (by linarith only [u.small]) t0)
  have d := sub_le_sub (u.stationary_low i) w
  have b := mul_le_mul_of_nonneg_right d k0
  have h := mul_le_mul_of_nonneg_left cap (mul_pos a p).le
  have l := mul_le_mul_of_nonneg_left nt (mul_pos a p).le
  have j := mul_le_mul_of_nonneg_right w t0
  have z := mul_le_mul_of_nonneg_right kt p.le
  have pos := mul_nonneg (mul_pos a p).le t0
  unfold ε at b h l j z error pos ⊢
  linarith only [b,h,l,j,z,error,pos]

end
end AHC.Schedule
