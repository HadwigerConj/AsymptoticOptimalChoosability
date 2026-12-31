import AsymptoticHadwiger.LocalBudget
import AsymptoticHadwiger.CellPartition

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local Coin
variable [Fintype V] [DecidableEq V] {d l : ℕ} {δ : ℝ}

/-- A family of partial partitions chosen before the colouring starts. -/
structure Prepared (G : SimpleGraph V) (r : ℕ) (a b ε : ℝ) (n : ℕ) where
  vertices : Fin n → Finset V
  tiles : ∀ j, Tiling G (vertices j) r a b
  failures : ∀ v, (Records.count univ (fun j => v ∉ vertices j):ℝ) ≤ ε*n

theorem prepare {ε : ℝ} (T : Trial G r a b (ε/2)) (deg : Bounded G univ D) (d : 0 ≤ D)
    (large : Real.log 4 + ((r+r:ℕ):ℝ)*Real.log (1+D) ≤ ε*n/8) :
    Nonempty (Prepared G r a b ε n) := by
  letI := T.dec
  obtain ⟨S,_,keep⟩ := concentrate (L := fun _ => (univ : Finset (Fin n)))
    deg d T.valid T.nonempty T.determined T.survival (fun _ => Subset.rfl)
    (fun _ => by simp) large
  exact ⟨⟨fun j => T.outcome (S j),fun j => T.tiles (S j),keep⟩⟩

omit [Fintype V] in
theorem Prepared.fraction {ε : ℝ} (P : Prepared G r a b ε n) (x : V) :
    (1-ε)*n ≤ (Records.count univ (fun j => x ∈ P.vertices j):ℝ) := by
  have eq : Records.count univ (fun j => x ∈ P.vertices j) +
      Records.count univ (fun j => x ∉ P.vertices j) = n := by
    rw [count_eq,count_eq,card_filter_add_card_filter_not]
    simp
  have z := congrArg (Nat.cast : ℕ → ℝ) eq
  rw [Nat.cast_add] at z
  linarith only [z,P.failures x]


end
end AHC.Cells

namespace AHC.Schedule
open Finset Filter Real Cells Local
noncomputable section
variable (u : Schedule) (i : Fin u.L)

/-- A linear number of trials suffices for the prepared partitions
in the assignment to windows. -/
theorem prepared : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop,
    ∃ r : ℕ, (r:ℝ) ≤ K * log t ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        HadAtMost G t → Bounded G univ ((t:ℝ)^(1+u.β i)) →
        Nonempty (Prepared G r ((t:ℝ)^(1+u.η i)) ((t:ℝ)^(1-u.c i/4)) u.ε t) := by
  obtain ⟨K,k,h⟩ := u.cells i
  refine ⟨K,k,?_⟩
  filter_upwards [h,log_budget 1 k (add_pos zero_lt_one (u.β_pos i)) u.positive]
    with t part bound
  obtain ⟨r,diam,law⟩ := part
  refine ⟨r,diam,?_⟩
  intro V _ _ G minor deg
  exact prepare (law G minor deg).some deg (by positivity)
    (bound r (by simpa using diam) t le_rfl)

end
end AHC.Schedule
