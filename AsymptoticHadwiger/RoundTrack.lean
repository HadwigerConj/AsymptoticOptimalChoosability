import AsymptoticHadwiger.RoundOrder
import AsymptoticHadwiger.RoundBounds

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

def mass (U W : Finset V) (w : V → ℝ) := ∑ v ∈ U ∩ W, w v

/-- The one-sided inequalities after h rounds, including the
remaining lists of the vertices already coloured. -/
structure Track (R₀ : V → Finset C) (h : ℕ) (U : Finset V) (R : V → Finset C) : Prop where
  live : U ⊆ P.groupAt i q
  sub : ∀ x ∈ P.groupAt i q, R x ⊆ R₀ x
  lists : ∀ x ∈ P.groupAt i q,
    u.unspent h*(R₀ x).card - u.lossBound i t h ≤ ((R x).card:ℝ)
  later : ∀ x ∈ P.groupAt i q,
    ((U ∩ O.later x).card:ℝ) ≤ u.thin h*(O.later x).card + u.lossBound i t h
  tests : ∀ x ∈ P.groupAt i q, ∀ j, x ∈ (P.tiles i q).vertices j →
    ∀ w ∈ P.family i q j x, mass U (P.block i q j x) w ≤
      u.thin h*mass (P.groupAt i q) (P.block i q j x) w + u.lossBound i t h

omit [DecidableEq C] in
theorem first_round (R₀ : V → Finset C) : Track O R₀ 0 (P.groupAt i q) R₀ := by
  refine ⟨Subset.rfl,fun _ _ => Subset.rfl,?_,?_,?_⟩
  · simp [unspent,lossBound]
  · intro x _
    simpa only [thin,pow_zero,one_mul,lossBound,Nat.cast_zero,zero_mul,add_zero] using
      (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (inter_subset_right :
        P.groupAt i q ∩ O.later x ⊆ O.later x)))
  simp [thin,lossBound]

variable {O} (a : Track O R₀ h U R) (init : P.Initial i q R₀)
  (bd : u.Bounds i t B) (last : h ≤ u.steps t)

namespace Track
include a bd last

omit [DecidableEq C] in
theorem sampled (b : x ∈ P.groupAt i q) (l : x ∈ (P.tiles i q).vertices j) :
    Tokens.Sampled (P.block i q j x) (U ∩ P.block i q j x) (P.family i q j x)
      t u.ξ (u.share i h) := by
  intro w e
  have mass0 : 0 ≤ mass (P.groupAt i q) (P.block i q j x) w := by
    apply sum_nonneg
    intro y s
    exact (((P.cell_law b l).weights w e).1 y (mem_inter.mp s).2).1
  apply (a.tests x b j l w e).trans
  have d := mul_le_mul_of_nonneg_right (u.thin_le h) mass0
  have n := mul_le_mul_of_nonneg_left (P.assigned_bound b l w e) (u.unspent_pos h).le
  have loss := (bd.error h last).2
  unfold share at loss ⊢
  unfold mass at d ⊢
  unfold ε at n
  linarith only [d,n,loss]

include init

omit [DecidableEq C] in
theorem length (b : x ∈ P.groupAt i q) :
    u.need G P.level t q L x*u.share i h ≤ ((R x).card:ℝ) := by
  have z := (bd.error h last).2
  have v := mul_le_mul_of_nonneg_left (init x b).2.2 (u.unspent_pos h).le
  have d := a.lists x b
  have e := (P.in_group.mp b).1
  have nn := mul_nonneg (mul_pos u.pos (u.share_pos i h)).le (Nat.cast_nonneg (α:=ℝ) t)
  unfold high at v
  rw [e] at v
  unfold need
  unfold share at z nn ⊢
  linarith only [d,v,z,nn]

omit [DecidableEq C] in
theorem lower (lo : 1 ≤ L) (b : x ∈ P.groupAt i q) :
    100*u.ξ*t*u.share i h ≤ ((R x).card:ℝ) :=
  (mul_le_mul_of_nonneg_right (u.need_lower P.valid (P.inside b).1 lo)
    (u.share_pos i h).le).trans (a.length init bd last b)

omit [DecidableEq C] in
theorem ready (lo : 1 ≤ L) : P.Ready i q U R (u.share i h) := by
  refine ⟨a.live,(bd.error h last).1,fun _ m => a.length init bd last (a.live m),?_,
    fun x m => (a.sub x m).trans (init x m).1,fun x m c d => (init x m).2.1 c (a.sub x m d),
    fun _ b _ l => a.sampled bd last b l⟩
  intro x m
  have p := u.share_pos i h
  have y := u.pos
  have b := bd.big
  exact Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity)
    (a.lower init bd last lo (a.live m)))

end Track
end
end AHC.Schedule.Timing.Input
