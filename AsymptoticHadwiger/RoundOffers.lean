import AsymptoticHadwiger.RoundCells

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

/-- Conditions for applying the cell distribution at the start of a round. -/
structure Ready (i : Fin u.L) (q : ℕ) (U : Finset V) (R : V → Finset C) (ψ : ℝ) : Prop where
  live : U ⊆ P.groupAt i q
  scale : u.φ i*(log t)^(-2/u.ξ) ≤ ψ
  size : ∀ x ∈ U, u.need G P.level t q L x*ψ ≤ ((R x).card:ℝ)
  positive : ∀ x ∈ U, 0 < (R x).card
  sub : ∀ x ∈ P.groupAt i q, R x ⊆ lists x
  fits : ∀ x ∈ P.groupAt i q, ∀ c ∈ R x, P.fits x c
  sample : ∀ x ∈ P.groupAt i q, ∀ j, x ∈ (P.tiles i q).vertices j →
    Tokens.Sampled (P.block i q j x) (U ∩ P.block i q j x) (P.family i q j x) t u.ξ ψ

abbrev Offers (i : Fin u.L) (q : ℕ) (U : Finset V) (R : V → Finset C) :=
  ∀ k, (P.tiles i q).Offer G (P.eligible U R k) ⌈(t:ℝ)^(2*u.η i)⌉₊ (target u R)

variable {P} (h : P.Ready i q U R ψ)

namespace Ready
include h

omit [DecidableEq C] in
theorem limited (l : x ∈ P.groupAt i q) (m : x ∈ (P.tiles i q).vertices j)
    (s : W ⊆ U ∩ P.block i q j x) :
    Tokens.Sampled (P.block i q j x) W (P.family i q j x) t u.ξ ψ := by
  intro w e
  apply le_trans _ (h.sample x l j m w e)
  exact sum_le_sum_of_subset_of_nonneg s fun y n _ =>
    (((P.cell_law l m).weights w e).1 y (mem_inter.mp n).2).1

theorem draw (l : x ∈ P.eligible U R k) (m : x ∈ (P.tiles i q).vertices j) :
    let Y := P.eligible U R k ∩ P.block i q j x
    Distribution G ⌈(t:ℝ)^(2*u.η i)⌉₊ Y (target u R) ∧
      ∀ y ∈ Y, target u R y ≤ (t:ℝ)^(-1+u.β i) := by
  let Y := P.eligible U R k ∩ P.block i q j x
  have a := h.live (P.eligible_sub k l)
  have d : Y ⊆ U ∩ P.block i q j x := inter_subset_inter (P.eligible_sub k) Subset.rfl
  have s : Y ⊆ U := d.trans inter_subset_left
  have e (y : V) (r : y ∈ Y) := (P.eligible_key (mem_inter.mp r).1).2.1
  have g : Y.filter (fun y => k.1 ∈ R y) = Y := filter_true_of_mem e
  obtain ⟨law,cap⟩ := (P.cell_law a m).draw Y inter_subset_right
    (fun y b => P.belongs (h.live (s b))) ψ h.scale (h.limited a m d) R
    (fun y b => h.size y (s b)) k.1
  rw [g] at law
  refine ⟨law,fun y b => ?_⟩
  have w := cap y b
  rw [if_pos (e y b)] at w
  exact w

theorem cap (k : C × Finset V) (v : V) (b : v ∈ P.eligible U R k) :
    0 ≤ target u R v ∧ target u R v ≤ (t:ℝ)^(-1+u.β i) := by
  obtain ⟨j,e⟩ := P.retained v i q
  exact ⟨target_nn v,(h.draw b e).2 v
    (mem_inter.mpr ⟨b,((P.tiles i q).tiles j).mem _ e⟩)⟩

theorem offers : Nonempty (P.Offers i q U R) := by
  refine ⟨fun k => Classical.choice ((P.tiles i q).offer ?_)⟩
  intro j x m
  obtain ⟨a,b⟩ := mem_inter.mp m
  exact (h.draw a b).1

theorem valid (Q : P.Offers i q U R) (k : C × Finset V) (z : Ticket (Tiling.Bits V) t) :
    Prepared.winners Q k z ⊆ P.eligible U R k ∧
      G.IsIndepSet ↑(Prepared.winners Q k z) := by
  apply Prepared.legal
  intro x m y n e
  exact ⟨e,P.inside (h.live (P.eligible_sub k m)),P.inside (h.live (P.eligible_sub k n))⟩

end Ready
end
end AHC.Schedule.Timing.Input
