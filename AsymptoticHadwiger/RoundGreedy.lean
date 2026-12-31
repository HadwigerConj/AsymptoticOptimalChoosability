import AsymptoticHadwiger.RoundTrack

namespace AHC.Schedule
open Finset Real Filter Coin Cells
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {t n m h : ℕ} {a b c : ℝ}

theorem loss_add (h t : ℕ) :
    u.lossBound i t (h+1) = u.lossBound i t h + u.tolerance i t := by
  simp only [lossBound,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem next_live (cur : b ≤ u.thin h*a + u.lossBound i t h)
    (one : c ≤ (1-u.drop)*b + u.tolerance i t) :
    c ≤ u.thin (h+1)*a + u.lossBound i t (h+1) := by
  have lo : 0 ≤ u.lossBound i t h := by unfold lossBound tolerance roundSlack; positivity
  have p := mul_le_mul_of_nonneg_left cur (sub_nonneg.mpr u.drop_lt.le)
  have n := mul_nonneg (u.pos.trans u.drop_gt).le lo
  rw [u.loss_add,thin,pow_succ']
  unfold thin at p
  linarith only [one,p,n]

theorem next_list (cur : u.unspent h*a - u.lossBound i t h ≤ b)
    (one : (1-u.ξ)*b - u.tolerance i t ≤ c) :
    u.unspent (h+1)*a - u.lossBound i t (h+1) ≤ c := by
  have lo : 0 ≤ u.lossBound i t h := by unfold lossBound tolerance roundSlack; positivity
  have p := mul_le_mul_of_nonneg_left cur (show 0 ≤ 1-u.ξ by linarith only [u.small])
  have n := mul_nonneg u.pos.le lo
  rw [u.loss_add,unspent,pow_succ']
  unfold unspent at p
  linarith only [one,p,n]

end
end AHC.Schedule

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local Cells
open Cells.Prepared
set_option synthInstance.maxSize 512
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {R : V → Finset C} {U W : Finset V} {i : Fin u.L}
variable {j : Fin t} {ψ : ℝ} {k : C × Finset V}
variable {R₀ : V → Finset C} {h : ℕ} {P} (O : P.Order i q)

namespace Track

variable {O} (a : Track O R₀ (u.steps t) U R) (init : P.Initial i q R₀)
  (bd : u.Bounds i t B)
include a init bd

theorem finish (lo : 1 ≤ L) (hi : L ≤ 11/5) : Solves G U R := by
  obtain ⟨f,_⟩ := P.first lo hi
  apply O.greedy f a.live
  intro x l
  have b := a.live l
  have small : ((O.later x).card:ℝ) ≤ Levels.limit t := Nat.cast_le.mpr (O.bound x b)
  have d := (mul_le_mul_of_nonneg_left small (u.thin_pos (u.steps t)).le).trans bd.final
  have loss := (bd.error _ le_rfl).2
  have z := u.pos
  have r := u.share_pos i (u.steps t)
  have p := bd.big
  have g : 0 < u.ξ*u.share i (u.steps t)*t := by positivity
  apply Nat.cast_lt (α:=ℝ) |>.mp
  linarith only [a.later x b,d,loss,a.lower init bd le_rfl lo b,g]

end Track
end
end AHC.Schedule.Timing.Input
