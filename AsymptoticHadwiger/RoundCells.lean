import AsymptoticHadwiger.RoundEligible
import AsymptoticHadwiger.TileLottery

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

abbrev tiles (i : Fin u.L) (q : ℕ) := P.cells.partitions i q

def block (i : Fin u.L) (q : ℕ) (j : Fin t) (x : V) :=
  ((P.tiles i q).tiles j).cell x

def family (i : Fin u.L) (q : ℕ) (j : Fin t) (x : V) :=
  P.cells.tests i q (P.block i q j x)

omit [DecidableEq C] in
theorem inside (h : x ∈ P.groupAt i q) : u.inside i P.level q x := by
  obtain ⟨rfl,rfl⟩ := P.in_group.mp h
  exact P.interval x

omit [DecidableEq C] in
theorem belongs (h : x ∈ P.groupAt i q) : u.possible i G P.level t q x := by
  obtain ⟨rfl,rfl⟩ := P.in_group.mp h
  exact P.possible x

omit [DecidableEq C] in
theorem retained (x : V) (i : Fin u.L) (q : ℕ) :
    ∃ j, x ∈ (P.tiles i q).vertices j := by
  have e := (P.tiles i q).frequent x
  have b : 0 < 1-u.ε := by unfold ε; linarith only [u.small]
  have pos := (mul_pos b (by exact_mod_cast P.big : 0 < (t:ℝ))).trans_le e
  obtain ⟨j,h⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  exact ⟨j,(mem_filter.mp h).2⟩

omit [DecidableEq C] in
theorem cell_ok (h : x ∈ P.groupAt i q) (m : x ∈ (P.tiles i q).vertices j) :
    u.EligibleCell i G P.level q t P.radius (P.block i q j x) := by
  let D := (P.tiles i q).tiles j
  exact ⟨⟨x,D.mem x m,P.inside h⟩,D.size x m,D.short x m⟩

omit [DecidableEq C] in
theorem cell_law (h : x ∈ P.groupAt i q) (m : x ∈ (P.tiles i q).vertices j) :
    u.CellLaw i G P.level t q L (P.block i q j x) (P.family i q j x) :=
  P.cells.law i q _ (P.cell_ok h m)

omit [DecidableEq C] in
theorem assigned_bound (h : x ∈ P.groupAt i q) (m : x ∈ (P.tiles i q).vertices j)
    (w : V → ℝ) (e : w ∈ P.family i q j x) :
    (∑ y ∈ P.groupAt i q ∩ P.block i q j x, w y) ≤
      (1+5*u.ε)*u.φ i*(∑ y ∈ P.block i q j x, w y) + u.ξ*u.φ i*t/2 := by
  obtain ⟨rfl,rfl⟩ := P.in_group.mp h
  let s := P.slot x
  have n : P.cells.active x s j := m
  have a : w ∈ (P.cells.checks P.big).family x s j := by
    change w ∈ P.cells.family x s j
    unfold Table.family
    rw [if_pos n]
    exact e
  have d := P.assigned.weight x s j w a
  have b : (P.cells.checks P.big).cell x s j = P.block (P.scale x) (P.date x) j x := by
    change P.cells.selected x s j = _
    unfold Table.selected
    rw [if_pos n]
    rfl
  dsimp only at d
  rw [b] at d
  have g : P.groupAt (P.scale x) (P.date x) ∩ P.block (P.scale x) (P.date x) j x =
      (P.block (P.scale x) (P.date x) j x).filter
        (fun y => u.atTime (P.scale x) P.level (P.date x) y (P.slot y)) := by
    ext y
    simp only [mem_inter,in_group,mem_filter,atTime,date,scale]
    tauto
  rw [g]
  exact d

end
end AHC.Schedule.Timing.Input
