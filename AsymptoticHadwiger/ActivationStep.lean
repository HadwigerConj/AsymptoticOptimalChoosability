import AsymptoticHadwiger.ActivationStart

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {s : C × Finset V → ℕ} {z : C × Finset V → u.Move}
  {f g : V → C}

omit [DecidableEq C] in
theorem new_value (d : P.date x < p) (h : p ≤ P.date x+A.M)
    (lit : ∀ y, P.date y = p → P.lit s z y (g y))
    (y : V) (m : y ∈ P.marked x p) :
    P.weight (fun k => u.advance (s k) (z k)) x (p-P.date x-1) (g y) = P.bill x y := by
  obtain ⟨b,a⟩ := mem_filter.mp m
  have e := (mem_filter.mp b).2
  subst p
  exact P.value e d h (lit y rfl)

/-- The decrease due to newly used colours is charged to the corresponding
neighbours. The transition itself costs at most one tolerance. -/
theorem step (d : P.date x < p) (h : p ≤ P.date x+A.M)
    (r : P.enough (p+1) s f x) (good : P.stable p s f z)
    (eq : ∀ y, p < P.date y → g y = f y)
    (lit : ∀ y, P.date y = p → P.lit s z y (g y)) :
    P.enough p (fun k => u.advance (s k) (z k)) g x := by
  let n := p-P.date x-1
  let w := P.weight (fun k => u.advance (s k) (z k)) x n
  have e : p-P.date x = n+1 := by unfold n; omega
  have val (c : C) : u.after (P.scale x) (p-P.date x) (s (P.key x c)) (z (P.key x c)) =
      w c := by rw [e,after]; rfl
  have move := good x
  simp only [val] at move
  have pay := deduct (P.marked x p) (P.unused x (p+1) f) g w (P.bill x)
    (fun y _ => P.bill_nn x y) (fun y m => (P.new_value d h lit y m).le)
  rw [← P.update x eq] at pay
  unfold enough at r ⊢
  rw [show p+1-P.date x-1 = p-P.date x by omega] at r
  have debit : error A t (p-P.date x) + A.tolerance*t = error A t n := by
    rw [e,error,error,Nat.cast_add,Nat.cast_one]
    ring
  rw [P.split_bill]
  change P.start x - _ - error A t n ≤ ∑ c ∈ P.unused x p g, w c
  linarith only [move,pay,r,debit]

end
end AHC.Schedule.Timing.Input
