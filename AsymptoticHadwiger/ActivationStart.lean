import AsymptoticHadwiger.ActivationBill
import AsymptoticHadwiger.ActivationShared

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {s : C × Finset V → ℕ} {z : C × Finset V → u.Move}
  {f g : V → C}

def start (x : V) := (u.stationary (P.scale x)-A.ω)*u.listSize L t

def error (A : u.Timing) (t n : ℕ) := ((A.M:ℝ)-n)*(A.tolerance*t)

def weight (s : C × Finset V → ℕ) (x : V) (n : ℕ) (c : C) :=
  u.factor (P.scale x) n (s (P.key x c))

def enough (p : ℕ) (s : C × Finset V → ℕ) (f : V → C) (x : V) :=
  P.start x - (∑ y ∈ P.served x p, P.bill x y) - error A t (p-P.date x-1) ≤
    ∑ c ∈ P.unused x p f, P.weight s x (p-P.date x-1) c

/-- At the first tracked step all previously coloured neighbours
are far enough away to use the mixing estimate. -/
theorem initial (bd : ∀ k, s k ≤ u.maxB) (f : V → C) (x : V)
    (eq : p = P.date x + A.M + 1) : P.enough p s f x := by
  have h (c : C) := abs_le.mp (A.mix (P.scale x) A.M (by omega) _ (bd (P.key x c)))
  have init : P.start x ≤ ∑ c ∈ lists x, P.weight s x A.M c := by
    calc
      _ = ∑ _ ∈ lists x, (u.stationary (P.scale x)-A.ω) := by
        rw [sum_const,nsmul_eq_mul,P.size,mul_comm]
        rfl
      _ ≤ _ := sum_le_sum fun c _ => by unfold weight; linarith only [(h c).1]
  have far (y : V) (b : y ∈ P.served x p) :
      P.weight s x A.M (f y) ≤ P.bill x y := by
    have a := (mem_filter.mp b).2
    change _ ≤ u.charge _ A.M A.ω (P.scale y) (P.date y-P.date x)
    rw [charge,if_neg (by omega : ¬P.date y-P.date x ≤ A.M)]
    unfold weight
    linarith only [(h (f y)).2]
  have r := init.trans (deduct (P.served x p) (lists x) f (P.weight s x A.M)
    (P.bill x) (fun y _ => P.bill_nn x y) far)
  unfold enough unused error
  rw [show p-P.date x-1 = A.M by omega,sub_self,zero_mul,sub_zero]
  exact sub_le_iff_le_add.mpr r

def stable (p : ℕ) (s : C × Finset V → ℕ) (f : V → C) (z : C × Finset V → u.Move) :=
  ∀ x, (∑ c ∈ P.unused x (p+1) f, P.weight s x (p-P.date x) c) - A.tolerance*t ≤
    ∑ c ∈ P.unused x (p+1) f,
      u.after (P.scale x) (p-P.date x) (s (P.key x c)) (z (P.key x c))

theorem stable_move [Fintype C] (lo : 1 ≤ L) (hi : L ≤ 11/5)
    (b : 0 < B) (cheap : Affordable A t B) (p : ℕ) (s : C × Finset V → ℕ) (f : V → C) :
    ∃ z, P.stable p s f z :=
  P.choose_moves lo hi b cheap _ (fun x => P.unused_sub x (p+1) f) s p

end
end AHC.Schedule.Timing.Input
