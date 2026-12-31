import AsymptoticHadwiger.WindowChecks
import AsymptoticHadwiger.CellRates

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

open Coin
variable [DecidableEq V] {M : ℕ} {ω : ℝ} {W : Finset (V → ℝ)} {X : Finset V}

def Rates (ω ρ : ℝ) :=
  ρ ≤ ω^2/32 ∧ ∀ i : Fin u.L, 2*ρ ≤ (u.margin i)^2/32

theorem rates (o : 0 < ω) : ∃ ρ : ℝ, 0 < ρ ∧ u.Rates ω ρ := by
  obtain ⟨j,_,b⟩ := exists_min_image univ u.margin ⟨u.first,mem_univ _⟩
  have a := u.margin_pos j
  let z := min (ω^2/32) ((u.margin j)^2/64)
  refine ⟨z,by unfold z; positivity,min_le_left _ _,fun i => ?_⟩
  have h : z ≤ (u.margin j)^2/64 := min_le_right _ _
  linarith only [h,pow_le_pow_left₀ a.le (b i (mem_univ _)) 2]

theorem family_overhead {ρ : ℝ} (p : 0 < ρ) :
    ∀ᶠ t : ℕ in atTop, ∀ i : Fin u.L,
      (t:ℝ)^(1-9*u.r i/500) ≤ ρ*t := by
  rw [Filter.eventually_all]
  intro i
  have h := term_bound p (show 1-9*u.r i/500 < 1 by linarith only [u.r_pos i])
  simpa only [Real.rpow_one] using h

theorem union_two {α : Type} [DecidableEq α] {I : Finset α} {p : α → ℝ}
    (v : Valid I p) (E D : Finset α → Prop) :
    prob I p (fun S => E S ∨ D S) ≤ prob I p E + prob I p D := by
  unfold prob
  rw [← avg_add]
  apply v.mono
  intro S _
  by_cases m : E S <;> by_cases n : D S <;> norm_num [flag,m,n]

variable {u} (C : u.Checks V t) {ρ : ℝ}

theorem Checks.tail (h : u.Spaced) (level : Levelled (u.scales D) G l t)
    (tp : 0 < t) (A : u.Assign G l t) (o : 0 < ω) (small : ω ≤ 1)
    (mix : u.Mixed M ω) (rate : u.Rates ω ρ)
    (loss : ∀ i, (t:ℝ)^(1-9*u.r i/500) ≤ ρ*t) (x : V) (s : u.Slot) :
    prob univ A.law (fun S => C.fails G l M ω x s (fun y => A.pick y S)) ≤
      (1+(t:ℝ))*exp (-(ρ*t)) := by
  let q := l x + s.2.val
  let P (S : Finset (V × u.Slot)) :=
    u.costly s.1 l M ω q t (above G l x q) (fun y => A.pick y S)
  let E (j : Fin t) (S : Finset (V × u.Slot)) :=
    u.cellFails s.1 l q t (C.cell x s j) (C.family x s j) (fun y => A.pick y S)
  have pt : prob univ A.law P ≤ exp (-(ρ*t)) := by
    apply (u.price_tail s.1 h level tp A o small mix
      (fun y m => mem_upper.mp (mem_filter.mp m).1)
      (u.above_size level x (show l x ≤ q by unfold q; omega))).trans
    rw [exp_le_exp,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right rate.1 (Nat.cast_nonneg _))
  have wt (j : Fin t) : prob univ A.law (E j) ≤ exp (-(ρ*t)) := by
    apply (u.cell_tail s.1 h level tp A q (C.weights x s j)).trans
    have b : ((C.family x s j).card:ℝ) ≤ exp (ρ*t) :=
      le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
        ((log_le_iff_le_exp (by positivity)).mp ((C.count x s j).trans (loss s.1)))
    apply (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (rate.2 s.1) (Nat.cast_nonneg (α:=ℝ) t)]
  have ev : prob univ A.law (fun S => ∃ j, E j S) ≤ (t:ℝ)*exp (-(ρ*t)) := by
    have l := (A.valid.union_bound univ E).trans (sum_le_sum fun j _ => wt j)
    simpa only [mem_univ,true_and,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using l
  rw [add_mul,one_mul]
  exact (union_two A.valid P (fun S => ∃ j, E j S)).trans (add_le_add pt ev)

end
end AHC.Schedule
