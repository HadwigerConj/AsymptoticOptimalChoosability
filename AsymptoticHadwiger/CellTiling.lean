import AsymptoticHadwiger.CellRules
import AsymptoticHadwiger.LocalSteps

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local Coin
variable [Fintype V] [DecidableEq V] {d l : ℕ} {δ : ℝ}

/-- The nonempty fibres give the actual cells. Arcs point from
their tail to their head. -/
structure Tiling (G : SimpleGraph V) (T : Finset V) (d : ℕ) (a b : ℝ) where
  cell : V → Finset V
  mem : ∀ x ∈ T, x ∈ cell x
  sub : ∀ x ∈ T, cell x ⊆ T
  same : ∀ x ∈ T, ∀ y ∈ cell x, cell x = cell y
  size : ∀ x ∈ T, ((cell x).card:ℝ) ≤ a
  short : ∀ x ∈ T, Short G d (cell x)
  arc : V → V → Prop
  edges : ∀ x y, arc x y → x ∈ T ∧ y ∈ T ∧ G.Adj x y ∧ cell x ≠ cell y
  covers : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → cell x ≠ cell y → arc x y ∨ arc y x
  unique : ∀ x y, arc x y → ¬ arc y x
  limit : ∀ x ∈ T, (Records.count T (arc x):ℝ) ≤ b

/-- Cells and orientations from different regions can be combined
because no edge joins two regions. -/
theorem combine {g : V → Finset V} {f : Finset V → Finset V}
    (h : Separated G 2 d g) (e : ∀ H, Eligible G H a b (f H))
    (m : ∀ x, x ∈ T ↔ x ∈ f (g x)) : Nonempty (Tiling G T d a b) := by
  choose c dir o k using fun H => (e H).orient
  let cell (x : V) := (f (g x)).filter fun y => c (g x) x = c (g x) y
  let arc (x y : V) := dir (g x) x y
  have own (x : V) (n : x ∈ T) := (e (g x)).1 ((m x).mp n)
  have sub (x y : V) (n : y ∈ f (g x)) : y ∈ T ∧ g x = g y := by
    have eq := h.same x y ((e _).1 n)
    exact ⟨(m y).mpr (eq ▸ n),eq⟩
  have inside (x : V) : cell x ⊆ g x :=
    (filter_subset _ _).trans (e _).1
  have same (x y : V) (n : y ∈ cell x) : cell x = cell y := by
    have eq := (sub x y (mem_filter.mp n).1).2
    have z := (mem_filter.mp n).2
    unfold cell
    rw [← eq,z]
  have both (x y : V) (n : arc x y) := (o (g x)).edges x y n
  refine ⟨⟨cell,fun x n => mem_filter.mpr ⟨(m x).mp n,rfl⟩,
    fun x _ y n => (sub x y (mem_filter.mp n).1).1,fun x _ => same x,
    fun x n => k _ _ ((m x).mp n),
    fun x _ y n z w => h.diam x y (inside x n) z (inside x w),arc,?_,?_,?_,?_⟩⟩
  · intro x y n
    obtain ⟨i,j,w,u⟩ := both x y n
    obtain ⟨s,t⟩ := sub x y j
    refine ⟨(m x).mpr i,s,w,fun eq => u (mem_filter.mp (show y ∈ cell x from ?_)).2⟩
    rw [eq]
    exact mem_filter.mpr ⟨(m y).mp s,rfl⟩
  · intro x i y j w u
    have eq := h.apart x y ((Local.edge w).mono (by decide)) ⟨_,own x i⟩ ⟨_,own y j⟩
    have t : y ∈ f (g x) := by rw [eq]; exact (m y).mp j
    have diff : c (g x) x ≠ c (g x) y := fun z => u (same x y (mem_filter.mpr ⟨t,z⟩))
    unfold arc
    rw [← eq]
    exact (o _).covers x ((m x).mp i) y t w diff
  · intro x y n
    have eq := (sub x y (both x y n).2.1).2
    unfold arc
    rw [← eq]
    exact (o _).unique x y n
  intro x i
  apply le_trans _ ((o _).limit x ((m x).mp i))
  apply Nat.cast_le.mpr
  unfold Records.count
  apply card_le_card
  intro y j
  have n := (mem_filter.mp j).2
  exact mem_filter.mpr ⟨(both x y n).2.1,n⟩


end
end AHC.Cells
