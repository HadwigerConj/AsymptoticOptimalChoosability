import AsymptoticHadwiger.WindowPartitions
import AsymptoticHadwiger.CellLawClique

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Cells
variable {L : ℝ} {j : Fin t} {r : ℕ}

def EligibleCell (G : SimpleGraph V) (l : V → ℕ) (q t d : ℕ) (X : Finset V) :=
  (∃ x ∈ X, u.inside i l q x) ∧ (X.card:ℝ) ≤ (t:ℝ)^(1+u.η i) ∧
    Short (u.ambient i G l q) d X

def Supply (G : SimpleGraph V) (l : V → ℕ) (t d : ℕ) (L : ℝ) :=
  ∀ i q X, u.EligibleCell i G l q t d X → ∃ W, u.CellLaw i G l t q L X W

/-- Each actual cell has one family of tests shared by all its
vertices. The tests are indexed by the cell, independently of a centre. -/
structure Table (G : SimpleGraph V) (l : V → ℕ) (t d : ℕ) (L : ℝ) where
  partitions : ∀ i q, u.Partitions i G l q t d
  tests : Fin u.L → ℕ → Finset V → Finset (V → ℝ)
  law : ∀ i q X, u.EligibleCell i G l q t d X → u.CellLaw i G l t q L X (tests i q X)

theorem table (p : ∀ i q, Nonempty (u.Partitions i G l q t d))
    (h : u.Supply G l t d L) : Nonempty (u.Table G l t d L) := by
  have e (i : Fin u.L) (q : ℕ) (X : Finset V) :
      ∃ W, u.EligibleCell i G l q t d X → u.CellLaw i G l t q L X W := by
    by_cases a : u.EligibleCell i G l q t d X
    · obtain ⟨W,w⟩ := h i q X a
      exact ⟨W,fun _ => w⟩
    exact ⟨∅,fun m => (a m).elim⟩
  choose W ok using e
  exact ⟨⟨fun i q => (p i q).some,W,ok⟩⟩

theorem supplied {a : ℝ} (k : 0 < K) (transfer : TransferInput L a)
    (low : 2 ≤ L) (high : L ≤ 11/5) (int : ∃ N : ℕ, u.ξ*N = 1)
    (gap : u.ξ/10000000000 < a) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {l : V → ℕ} {D d : ℕ}, HadAtMost G t → Levelled (u.scales D) G l t →
      (d:ℝ) ≤ K*log t → u.Supply G l t d L := by
  filter_upwards [Filter.eventually_all.mpr (fun i => u.roots i k),
    Filter.eventually_all.mpr (fun i => u.with_roots i transfer low high int gap)]
    with t root laws
  intro V _ _ G l D d minor level rad i q X h
  obtain ⟨⟨x,m,a⟩,size,short⟩ := h
  let H := ball (u.ambient i G l q) d x
  have sub : X ⊆ H := fun y n => mem_ball.mpr (short x m y n)
  have below (y : V) (n : y ∈ H) := (u.ambient_ball i a n).1
  obtain ⟨R⟩ := root i level (u.ambient_sub i) rad below
  exact laws i minor size sub (fun y n => below y (sub n)) R

theorem clique_supply {s : ℕ} (hs : 3 ≤ s)
    (gap : u.ξ/10000000000 < 1/(2*(s:ℝ)-3)) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {l : V → ℕ} {D d : ℕ}, Levelled (u.scales D) G l t →
      G.CliqueFree s → u.Supply G l t d 1 := by
  have small (i : Fin u.L) : u.η i < 1/(2*(s:ℝ)-3) := by
    unfold η
    linarith only [gap,mul_le_of_le_one_right u.pos.le (u.r_le i)]
  filter_upwards [Filter.eventually_all.mpr (fun i => u.clique_cells i hs (small i))]
    with t laws
  intro V _ _ G l D d level free i q X h
  exact ⟨∅,laws i level free h.2.1⟩

end
end AHC.Schedule
