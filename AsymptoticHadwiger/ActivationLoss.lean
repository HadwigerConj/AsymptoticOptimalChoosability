import AsymptoticHadwiger.ActivationMove

namespace AHC.Schedule
open Finset Coin Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n j : ℕ} {a B : ℝ}

variable {α C : Type} [Fintype α] [DecidableEq α]

abbrev Trial (α : Type) [Fintype α] [DecidableEq α] :=
  Draw (fun _ : α => u.odds) (fun _ _ => True)

theorem trial : Nonempty (u.Trial α) := by
  apply draw _ (fun _ => u.odds_sum) (fun _ _ _ => trivial)
  intro _ m
  cases m with
  | none => norm_num [odds]
  | some h => exact div_nonneg (u.scale_pos h).le (by norm_num)

def loss (key : C → α) (A : Finset C) (s : α → ℕ) (n : ℕ) (e : ℝ)
    (z : α → u.Move) :=
  (∑ c ∈ A, u.after i n (s (key c)) (z (key c))) <
    (∑ c ∈ A, u.factor i n (s (key c))) - e

theorem loss_bound (D : u.Trial α) {key : C → α} (inj : Function.Injective key)
    {A : Finset C} (size : A.card ≤ 3*t) (s : α → ℕ) (n : ℕ)
    (p : 0 < a) (tiny : a ≤ 1) :
    prob univ D.law (fun S => u.loss i key A s n (a*t) (fun x => D.pick x S)) ≤
      exp (-(a^2/32)*t) := by
  let F (c : C) (S : Finset (α × u.Move)) :=
    u.after i n (s (key c)) (D.pick (key c) S)
  have sep : Separate univ A (fun c => group u.Move (key c)) F 2 := by
    refine ⟨fun _ _ => subset_univ _,fun c _ => (D.reads (key c)).comp _,
      fun _ _ _ _ h => Copies.apart (inj.ne h) univ,?_⟩
    intro c _ S _
    obtain ⟨l,b⟩ := u.after_range i n (s (key c)) (D.pick (key c) S)
    exact ⟨l,b.trans (by norm_num)⟩
  have mean : ∑ c ∈ A, avg univ D.law (F c) = ∑ c ∈ A, u.factor i n (s (key c)) :=
    sum_congr rfl fun c _ => (D.expected (key c) (u.after i n (s (key c)))).trans
      (u.fair i _ _)
  have w : ∑ c ∈ A, avg univ D.law (F c) ≤ 4*t := by
    rw [mean]
    apply (sum_le_sum (s := A) (fun c _ => (u.factor_range i n (s (key c))).2)).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show A.card ≤ 4*t by omega)
  exact (sep.lower D.valid (show 0 ≤ a/16 by positivity) (by norm_num)
    (by linarith only [tiny]) w (a := a*t)
    (b := (∑ c ∈ A, u.factor i n (s (key c))) - a*t)
    (by rw [mean,sub_add_cancel])).trans (le_of_eq (congrArg exp (by ring)))

end
end AHC.Schedule
