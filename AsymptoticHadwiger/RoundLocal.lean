import AsymptoticHadwiger.RoundArea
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

omit [DecidableEq C] in
theorem later_near (O : P.Order i q) (a : x ∈ P.groupAt i q) :
    O.later x ⊆ P.area x := by
  intro y h
  obtain ⟨b,_,e⟩ := O.later_mem.mp h
  have k := u.ambient_near i (G := G) (l := P.level) (show u.maxB ≤ A.width by
    have := A.wide
    omega) (show (u.ambient i G P.level q).Adj x y from ⟨e,P.inside a,P.inside b⟩)
  exact mem_ball.mpr ((Local.edge k).mono (by omega))

omit [DecidableEq C] in
theorem block_near (m : x ∈ (P.tiles i q).vertices j) :
    P.block i q j x ⊆ P.area x := by
  intro y h
  let D := (P.tiles i q).tiles j
  have c := D.short x m _ (D.mem x m) _ h
  have a := A.wide
  exact mem_ball.mpr ((close_mono (u.ambient_near i (by omega : u.maxB ≤ A.width)) c).mono
    (by omega))

variable [Fintype C] (Q : P.Offers i q U R)

def exceeds (W : Finset V) (w : V → ℝ) (z : Action V C t) :=
  (1-u.drop)*(∑ y ∈ U ∩ W, w y) + u.tolerance i t < ∑ y ∈ P.live Q z ∩ W, w y

def shortList (i : Fin u.L) (R : V → Finset C) (x : V) (z : Action V C t) :=
  ((P.left R z x).card:ℝ) < (1-u.ξ)*(R x).card - u.tolerance i t

def cellFails (x : V) (j : Fin t) (z : Action V C t) :=
  x ∈ (P.tiles i q).vertices j ∧ ∃ w ∈ P.family i q j x,
    P.exceeds Q (P.block i q j x) w z

def fails (O : P.Order i q) (x : V) (z : Action V C t) :=
  x ∈ P.groupAt i q ∧ ((P.shortList i R x z ∨ P.exceeds Q (O.later x) (fun _ => 1) z)
    ∨ ∃ j, P.cellFails Q x j z)

variable {P} (h : P.Ready i q U R ψ)
  {z z' : Action V C t}

namespace Ready
include h

omit [Fintype C] in
theorem depends (m : y ∈ P.area x) (s : y ∈ U) (l : c ∈ R y) : P.key y c ∈ P.keys x :=
  mem_biUnion.mpr ⟨y,m,mem_image_of_mem _ (h.sub y (h.live s) l)⟩

omit [Fintype C] in
theorem selected_same (m : y ∈ P.area x) (eq : ∀ k ∈ P.keys x, z k = z' k)
    (k : C × Finset V) (l : y ∈ P.chosen Q z k) : y ∈ P.chosen Q z' k := by
  obtain ⟨v,r,a⟩ := P.eligible_key ((h.valid Q k (z k)).1 l)
  have b := h.depends m v r
  rw [a] at b
  unfold chosen
  rw [← eq k b]
  exact l

theorem same_live (e : W ⊆ P.area x) (eq : ∀ k ∈ P.keys x, z k = z' k) :
    P.live Q z ∩ W = P.live Q z' ∩ W := by
  ext y
  by_cases m : y ∈ W
  · have r (k : C × Finset V) : y ∈ P.chosen Q z k ↔ y ∈ P.chosen Q z' k :=
      ⟨h.selected_same Q (e m) eq k,h.selected_same Q (e m) (fun k w => (eq k w).symm) k⟩
    simp only [Input.live,mem_inter,Finset.mem_sdiff,mem_biUnion,r]
  simp [m]

omit [Fintype C] in
theorem same_left (s : x ∈ P.groupAt i q) (eq : ∀ k ∈ P.keys x, z k = z' k) :
    P.left R z x = P.left R z' x := by
  ext c
  simp only [left,Coin.rest,mem_filter]
  by_cases m : c ∈ R x
  · have a : x ∈ P.area x := mem_ball.mpr Local.self
    rw [eq _ (mem_biUnion.mpr ⟨x,a,mem_image_of_mem _ (h.sub x s m)⟩)]
  simp [m]

end Ready
end
end AHC.Schedule.Timing.Input
