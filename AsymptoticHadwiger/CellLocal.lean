import AsymptoticHadwiger.CellMix
import AsymptoticHadwiger.CellTiling

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local Coin
variable [Fintype V] [DecidableEq V] {d l : ℕ} {δ : ℝ}

namespace Mix
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {p : ι → ℝ}
  {U : Finset (Index ι V)} {g : Finset ι → V → Finset V}
  {w : Rules G d a b δ}

def draw (w : Rules G d a b δ) (U : Finset (Index ι V)) (H : Finset V) :=
  w.take H (pull univ (extra ι H) U)

def selected (I : Finset ι) (g : Finset ι → V → Finset V) (w : Rules G d a b δ)
    (U : Finset (Index ι V)) :=
  univ.filter fun x => x ∈ draw w U (g (pull I (left V) U) x)

theorem mem_selected (v : V) : v ∈ selected I g w U ↔
    v ∈ draw w U (g (pull I (left V) U) v) := by simp [selected]

theorem tiled (parts : ∀ S ⊆ I, Separated G 2 d (g S))
    (w : Rules G d a b δ) (U : Finset (Index ι V)) :
    Nonempty (Tiling G (selected I g w U) d a b) :=
  combine (parts _ (filter_subset _ _)) (f := draw w U) (fun H => w.ok H _) mem_selected

def support (f : ι → Finset V) : Index ι V → Finset V := Sum.elim f Prod.fst

theorem supported {f : ι → Finset V} (n : ∀ i ∈ I, (f i).Nonempty) :
    ∀ j ∈ I.map (left V) ∪ fresh ι V, (support f j).Nonempty := by
  intro j m
  rcases mem_union.mp m with s|s
  · obtain ⟨i,b,rfl⟩ := mem_map.mp s
    exact n i b
  obtain ⟨H,h,X,rfl⟩ := mem_fresh.mp s
  exact h

theorem determined {f : ι → Finset V} (parts : ∀ S ⊆ I, Separated G 2 d (g S))
    (det : Determined G l I f g) (w : Rules G d a b δ) :
    Determined G (max l d) (I.map (left V) ∪ fresh ι V) (support f)
      (fun U v => v ∈ selected I g w U) := by
  intro v S T _ _ agree
  have base : g (pull I (left V) S) v = g (pull I (left V) T) v := by
    refine det v _ _ (filter_subset _ _) (filter_subset _ _) ?_
    intro i m close
    have e := agree (left V i) (mem_union_left _ (mem_map_of_mem _ m))
      (fun u b => (close u b).mono (le_max_left _ _))
    simp only [pull,mem_filter,e]
  apply propext
  dsimp only
  rw [mem_selected,mem_selected,← base]
  let H := g (pull I (left V) S) v
  have eq : pull univ (extra ι H) S = pull univ (extra ι H) T ∨ ¬H.Nonempty := by
    by_cases h : H.Nonempty
    · left
      have r := parts (pull I (left V) S) (filter_subset _ _)
      ext X
      have b := agree (extra ι H X) (mem_union_right _ (included ι h
        (mem_map_of_mem _ (mem_univ X)))) (fun u m =>
          (r.diam v v (r.owner v h) u m).mono (le_max_right _ _))
      simp only [pull,mem_filter,b]
    exact .inr h
  change v ∈ draw w S H ↔ v ∈ draw w T H
  rcases eq with e|e
  · unfold draw
    rw [e]
  have no (A : Finset (Index ι V)) : v ∉ draw w A H :=
    fun m => e ⟨v,(w.ok H _).1 m⟩
  simp [no]

end Mix

end
end AHC.Cells
