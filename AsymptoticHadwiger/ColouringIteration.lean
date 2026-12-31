import AsymptoticHadwiger.RoundGreedy
import AsymptoticHadwiger.RoundSimultaneous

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

variable [Fintype C] {O}

namespace Track
variable (a : Track O R₀ h U R)
include a

theorem advance (Q : P.Offers i q U R) (z : Action V C t)
    (good : ∀ x, ¬ P.fails Q O x z) :
    Track O R₀ (h+1) (P.live Q z) (P.left R z) := by
  refine ⟨(show P.live Q z ⊆ U from sdiff_subset).trans a.live,?_,?_,?_,?_⟩
  · intro x b
    exact (filter_subset _ _).trans (a.sub x b)
  · intro x b
    exact u.next_list i (a.lists x b) (le_of_not_gt fun m => good x ⟨b,.inl (.inl m)⟩)
  · intro x b
    have l : ¬P.exceeds Q (O.later x) (fun _ => 1) z :=
      fun m => good x ⟨b,.inl (.inr m)⟩
    simp only [exceeds,not_lt,sum_const,nsmul_eq_mul,mul_one] at l
    exact u.next_live i (a.later x b) l
  intro x b j l w e
  exact u.next_live i (a.tests x b j l w e)
    (le_of_not_gt fun m => good x ⟨b,.inr ⟨j,l,w,e,m⟩⟩)

theorem solve (lo : 1 ≤ L) (hi : L ≤ 11/5) (init : P.Initial i q R₀)
    (bd : u.Bounds i t B) (last : h ≤ u.steps t) : Solves G U R := by
  induction e : u.steps t - h generalizing h U R with
  | zero =>
    have eq : h = u.steps t := by omega
    subst h
    exact a.finish init bd lo hi
  | succ n ih =>
    have ready := a.ready init bd last lo
    obtain ⟨Q⟩ := ready.offers
    obtain ⟨z,g⟩ := ready.choose_round Q bd lo hi O
    apply ready.lift Q z
    exact ih (a.advance Q z g) (by omega) (by omega)

end Track

theorem rounds (lo : 1 ≤ L) (hi : L ≤ 11/5)
    (minor : HadAtMost G t) (bounds : ∀ i, u.Bounds i t B) : P.Rounds := by
  intro i q R init
  obtain ⟨O⟩ := P.order minor i q
  exact (first_round O R).solve lo hi init (bounds i) (Nat.zero_le _)

end
end AHC.Schedule.Timing.Input
