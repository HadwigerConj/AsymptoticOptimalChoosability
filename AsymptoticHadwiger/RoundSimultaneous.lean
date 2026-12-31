import AsymptoticHadwiger.RoundTails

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

variable [Fintype C] {P} (h : P.Ready i q U R ψ) (Q : P.Offers i q U R)
  (bd : u.Bounds i t B) (D : Lottery Q u.ξ)

namespace Ready
include h bd

theorem cell_tail (a : x ∈ P.groupAt i q) (j : Fin t) :
    prob univ D.law (fun S => P.cellFails Q x j (fun k => D.pick k S)) ≤
      exp (u.logTests i t)*exp (-(4*u.rate i t)) := by
  by_cases n : x ∈ (P.tiles i q).vertices j
  · let E (w : V → ℝ) (S : Coins V (C × Finset V) t) :=
      P.exceeds Q (P.block i q j x) w (fun k => D.pick k S)
    have l := P.cell_law a n
    have size := ((P.tiles i q).tiles j).size x n
    have c : ((P.family i q j x).card:ℝ) ≤ exp (u.logTests i t) := by
      apply le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      exact (log_le_iff_le_exp (by positivity)).mp l.count
    simp only [cellFails,n,true_and]
    apply (D.valid.union_bound (P.family i q j x) E).trans
    apply (sum_le_sum (s := P.family i q j x)
      (fun w m => h.weight_tail Q bd D size w (l.weights w m).1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right c (exp_pos _).le
  simp only [cellFails,n,false_and,prob,flag,if_false,avg_const]
  positivity

theorem rare (lo : 1 ≤ L) (hi : L ≤ 11/5) (O : P.Order i q) (x : V) :
    prob univ D.law (fun S => P.fails Q O x (fun k => D.pick k S)) ≤
      exp (-(u.rate i t)) := by
  by_cases a : x ∈ P.groupAt i q
  · let E (S : Coins V (C × Finset V) t) := P.shortList i R x (fun k => D.pick k S)
    let F (S : Coins V (C × Finset V) t) :=
      P.exceeds Q (O.later x) (fun _ => 1) (fun k => D.pick k S)
    let J (j : Fin t) (S : Coins V (C × Finset V) t) :=
      P.cellFails Q x j (fun k => D.pick k S)
    have e := h.list_tail Q bd D lo hi a
    have s : ((O.later x).card:ℝ) ≤ u.capacity i t :=
      (Nat.cast_le.mpr (O.bound x a)).trans bd.later
    have f := h.weight_tail Q bd D s (fun _ => 1) (by intro _ _; norm_num)
    have k := (D.valid.union_bound univ J).trans
      (sum_le_sum (s := univ) (fun j _ => h.cell_tail Q bd D a j))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at k
    apply le_trans _ (group_failure P.big bd.large bd.log bd.tests)
    have r : prob univ D.law (fun S => E S ∨ F S) ≤ 2*exp (-(4*u.rate i t)) := by
      rw [two_mul (exp (-(4*u.rate i t)))]
      exact (union_two D.valid E F).trans (add_le_add e f)
    simp only [fails,a,true_and]
    simpa only [mem_univ,true_and] using
      (union_two D.valid (fun S => E S ∨ F S)
        (fun S => ∃ j ∈ univ, J j S)).trans (add_le_add r k)
  simp only [fails,a,false_and,prob,flag,if_false,avg_const]
  positivity

theorem choose_round (lo : 1 ≤ L) (hi : L ≤ 11/5) (O : P.Order i q) :
    ∃ z, ∀ x, ¬ P.fails Q O x z := by
  obtain ⟨D⟩ := Prepared.lottery Q P.big u.pos.le (by linarith only [u.small] : u.ξ ≤ 1)
  exact P.avoid Q lo hi bd D _ (h.detects Q O) (h.rare Q bd D lo hi O)

end Ready
end
end AHC.Schedule.Timing.Input
