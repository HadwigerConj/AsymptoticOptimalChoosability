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

def available (p : ℕ) (s : C × Finset V → ℕ) (f : V → C) (z : C × Finset V → u.Move)
    (x : V) := (P.unused x (p+1) f).filter (P.lit s z x)

theorem available_sub (p : ℕ) (s : C × Finset V → ℕ) (f : V → C)
    (z : C × Finset V → u.Move) (x : V) : P.available p s f z x ⊆ lists x :=
  (filter_subset _ _).trans (P.unused_sub _ _ _)

/-- At the assigned time the weight of a colour is its activation indicator.
Only the colours whose parts miss the required ball can be lost. -/
theorem final_step (x : V) (p : ℕ) (s : C × Finset V → ℕ) (f : V → C)
    (z : C × Finset V → u.Move) :
    (∑ c ∈ P.unused x (p+1) f, u.after (P.scale x) 0 (s (P.key x c)) (z (P.key x c))) ≤
      ((P.available p s f z x).card:ℝ) + A.ω*t := by
  let U := P.unused x (p+1) f
  let D := U.filter (fun c => ¬P.fits x c)
  have bd : (D.card:ℝ) ≤ A.ω*t := by
    apply le_trans _ (P.good x)
    apply Nat.cast_le.mpr
    unfold Records.count
    apply card_le_card
    intro c m
    obtain ⟨v,r⟩ := mem_filter.mp m
    simp only [Finset.mem_filter]
    exact ⟨P.unused_sub x (p+1) f v,r⟩
  let H := U.filter (fun c => u.fires (P.scale x) (s (P.key x c)) (z (P.key x c)))
  have inc : H ⊆ P.available p s f z x ∪ D := by
    intro c m
    obtain ⟨b,a⟩ := mem_filter.mp m
    by_cases r : P.fits x c
    · exact mem_union_left _ (mem_filter.mpr ⟨b,r,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨b,r⟩)
  have eq : (∑ c ∈ U, u.after (P.scale x) 0 (s (P.key x c)) (z (P.key x c))) =
      (H.card:ℝ) := by
    simp only [after,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  apply eq.le.trans
  have size := (card_le_card inc).trans (card_union_le _ _)
  exact le_trans (by exact_mod_cast size : (H.card:ℝ) ≤
    ((P.available p s f z x).card:ℝ) + D.card) (add_le_add le_rfl bd)

omit [DecidableEq C] in
theorem total (x : V) (p : ℕ) :
    (∑ y ∈ P.served x p, P.bill x y) ≤
      (1+5*u.ε)*u.φ (P.scale x)*(P.high x).card + 4*A.ω*t :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun y _ _ => P.bill_nn x y)).trans (P.assigned.price x (P.slot x))

theorem available_size (lo : 1 ≤ L) (hi : L ≤ 11/5) (big : 1 ≤ u.ε*t)
    (e : P.date x = p) (r : P.enough (p+1) s f x) (good : P.stable p s f z) :
    ((L+600*u.ξ)*t-(P.high x).card)*u.φ (P.scale x) ≤ ((P.available p s f z x).card:ℝ) := by
  have inc := P.interval x
  have num : ((P.high x).card:ℝ) ≤ (1+u.ξ)*t := u.above_size P.valid x inc.1
  have cost : A.ω*t ≤ u.ε*u.φ (P.scale x)*t :=
    mul_le_mul_of_nonneg_right (u.omega_small _ (A.close _).le) (Nat.cast_nonneg _)
  have j := u.initial_lists (P.scale x) lo hi big (A.close _).le num cost
  have move := good x
  unfold enough at r
  rw [show p+1-P.date x-1 = 0 by omega] at r
  rw [show p-P.date x = 0 by omega] at move
  unfold start error at r
  rw [Nat.cast_zero,sub_zero] at r
  linarith only [P.final_step x p s f z,P.total x (p+1),r,move,A.cost t,j]

end
end AHC.Schedule.Timing.Input
