import AsymptoticHadwiger.WindowTails
import AsymptoticHadwiger.LocalAvoid
import AsymptoticHadwiger.LevelEstimates

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

open Coin
variable [DecidableEq V] {M : ℕ} {ω : ℝ} {W : Finset (V → ℝ)} {X : Finset V}

theorem window_count (N : ℕ) {ρ : ℝ} (p : 0 < ρ) :
    ∀ᶠ t : ℕ in atTop, (N:ℝ)*((1+(t:ℝ))*exp (-(ρ*t))) ≤ exp (-(ρ/2*t)) := by
  let C := 2*((N:ℝ)+1)
  have c : 0 < C := by unfold C; positivity
  filter_upwards [log_gap (show 0 < C+1 by positivity) (show 0 < ρ/2 by positivity)
    (zero_lt_one : (0:ℝ)<1), Records.log_times.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with t h l a
  rw [rpow_zero,mul_one,rpow_one] at h
  have b : 1 ≤ (t:ℝ) := by exact_mod_cast a
  have f : (N:ℝ)*(1+t) ≤ C*t := by
    unfold C
    nlinarith only [b,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) N)]
  have ht := zero_lt_one.trans_le b
  have z : C*t ≤ exp (ρ/2*t) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul c.ne' ht.ne']
    change 1 ≤ log (t:ℝ) at l
    linarith only [h,log_le_self c.le,mul_le_mul_of_nonneg_left l c.le]
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (f.trans z) (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

variable {u} (C : u.Checks V t)

def Checks.bad (G : SimpleGraph V) (l : V → ℕ) (M : ℕ) (ω : ℝ) (x : V) (z : V → u.Slot) :=
  ∃ s, C.fails G l M ω x s z

theorem Checks.total {ρ : ℝ} (h : u.Spaced) (level : Levelled (u.scales D) G l t)
    (tp : 0 < t) (A : u.Assign G l t) (o : 0 < ω) (small : ω ≤ 1)
    (mix : u.Mixed M ω) (rate : u.Rates ω ρ)
    (loss : ∀ i, (t:ℝ)^(1-9*u.r i/500) ≤ ρ*t)
    (over : (Fintype.card u.Slot:ℝ)*((1+(t:ℝ))*exp (-(ρ*t))) ≤ exp (-(ρ/2*t))) (x : V) :
    prob univ A.law (fun S => C.bad G l M ω x (fun y => A.pick y S)) ≤
      exp (-(ρ/2*t)) := by
  let E (s : u.Slot) (S : Finset (V × u.Slot)) :=
    C.fails G l M ω x s (fun y => A.pick y S)
  have b := (A.valid.union_bound univ E).trans (sum_le_sum fun s _ =>
    C.tail h level tp A o small mix rate loss x s)
  apply le_trans _ over
  simpa only [bad,E,mem_univ,true_and,sum_const,card_univ,nsmul_eq_mul] using b

omit [DecidableEq V] in
theorem Checks.local {F : SimpleGraph V} {r : ℕ} (h : C.Nearby G F l M r)
    (x : V) (z z' : V → u.Slot) (e : ∀ y ∈ Local.ball F r x, z y = z' y) :
    C.bad G l M ω x z = C.bad G l M ω x z' := by
  unfold bad
  exact congrArg Exists (funext fun s => C.congr h x s z z' e)

end
end AHC.Schedule
