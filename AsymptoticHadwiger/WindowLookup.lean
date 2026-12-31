import AsymptoticHadwiger.WindowTable

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Cells
variable {L : ℝ} {j : Fin t} {r : ℕ}

variable {u} {i : Fin u.L} (P : u.Table G l t d L)

def time (l : V → ℕ) (v : V) (s : u.Slot) := l v + s.2.val

omit [Fintype V] [DecidableEq V] in
theorem in_slot (l : V → ℕ) (x : V) (s : u.Slot) :
    u.inside s.1 l (time l x s) x :=
  ⟨Nat.le_add_right _ _,Nat.add_lt_add_left s.2.isLt _⟩

namespace Table

def box (x : V) (s : u.Slot) (j : Fin t) :=
  (P.partitions s.1 (time l x s)).tiles j |>.cell x

def active (x : V) (s : u.Slot) (j : Fin t) :=
  x ∈ (P.partitions s.1 (time l x s)).vertices j

theorem eligible (x : V) (s : u.Slot) (j : Fin t) (h : P.active x s j) :
    u.EligibleCell s.1 G l (time l x s) t d (P.box x s j) := by
  let T := (P.partitions s.1 (time l x s)).tiles j
  exact ⟨⟨x,T.mem x h,in_slot l x s⟩,T.size x h,T.short x h⟩

def selected (x : V) (s : u.Slot) (j : Fin t) :=
  if P.active x s j then P.box x s j else ∅

def family (x : V) (s : u.Slot) (j : Fin t) :=
  if P.active x s j then P.tests s.1 (time l x s) (P.box x s j) else ∅

def checks (ht : 1 ≤ t) : u.Checks V t where
  cell := P.selected
  family := P.family
  weights := by
    intro x s j
    unfold family selected
    by_cases h : P.active x s j
    · rw [if_pos h,if_pos h]
      exact (P.law _ _ _ (P.eligible x s j h)).weights
    simp [h]
  count := by
    intro x s j
    unfold family
    by_cases h : P.active x s j
    · rw [if_pos h]
      exact (P.law _ _ _ (P.eligible x s j h)).count
    rw [if_neg h]
    exact u.count_empty _ ht

theorem selected_near (wide : u.maxB ≤ D) (x : V) (s : u.Slot) (j : Fin t) :
    P.selected x s j ⊆ ball (nearby G l D) d x := by
  by_cases m : P.active x s j
  · unfold selected
    rw [if_pos m]
    let T := (P.partitions s.1 (time l x s)).tiles j
    exact fun y n => mem_ball.mpr (close_mono (u.ambient_near _ wide)
      (T.short x m x (T.mem x m) y n))
  simp [selected,m]

theorem nearby_checks (ht : 1 ≤ t) (p : 1 ≤ d) {M : ℕ} (wide : u.maxB+M ≤ D) :
    (P.checks ht).Nearby G (nearby G l D) l M d := by
  refine ⟨P.selected_near (by omega),?_⟩
  intro x y e a b
  have step : (nearby G l D).Adj x y := ⟨e,by omega,by omega⟩
  exact mem_ball.mpr ((Local.edge step).mono p)

end Table
end
end AHC.Schedule
