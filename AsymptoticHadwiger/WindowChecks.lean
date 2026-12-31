import AsymptoticHadwiger.WindowPotential
import AsymptoticHadwiger.LocalTests

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

open Coin
variable [DecidableEq V] {M : ℕ} {ω : ℝ} {W : Finset (V → ℝ)} {X : Finset V}

def above (G : SimpleGraph V) (l : V → ℕ) (v : V) (q : ℕ) :=
  (upper l (q+2)).filter (G.Adj v)

omit [DecidableEq V] in
theorem above_size (level : Levelled (u.scales D) G l t) (v : V) {q : ℕ} (a : l v ≤ q) :
    ((above G l v q).card:ℝ) ≤ (1+u.ξ)*t := by
  apply le_trans _ (level.single v)
  apply Nat.cast_le.mpr
  apply degree_mono
  intro y m
  exact mem_upper.mpr ((Nat.add_le_add_right a 2).trans (mem_upper.mp m))

/-- For each vertex and each window containing its level, the cell
and the family of weight tests in each prepared partition. Use empty
sets when the vertex was discarded. -/
structure Checks (V : Type) (t : ℕ) where
  cell : V → u.Slot → Fin t → Finset V
  family : V → u.Slot → Fin t → Finset (V → ℝ)
  weights : ∀ x s j, ∀ w ∈ family x s j,
    (∀ y ∈ cell x s j, 0 ≤ w y ∧ w y ≤ 2) ∧ (∑ y ∈ cell x s j, w y) ≤ 3*t
  count : ∀ x s j, log (((family x s j).card:ℝ)+2) ≤ (t:ℝ)^(1-9*u.r s.1/500)

variable {u} (C : u.Checks V t)

def Checks.fails (G : SimpleGraph V) (l : V → ℕ) (M : ℕ) (ω : ℝ)
    (x : V) (s : u.Slot) (z : V → u.Slot) :=
  let q := l x + s.2.val
  u.costly s.1 l M ω q t (above G l x q) z ∨
    ∃ j, u.cellFails s.1 l q t (C.cell x s j) (C.family x s j) z

open Local

def Checks.Nearby (G F : SimpleGraph V) (l : V → ℕ) (M r : ℕ) :=
  (∀ x s j, C.cell x s j ⊆ ball F r x) ∧
  ∀ x y, G.Adj x y → l x ≤ l y → l y ≤ l x + u.maxB + M → y ∈ ball F r x

omit [DecidableEq V] in
theorem Checks.congr {F : SimpleGraph V} {r : ℕ} (h : C.Nearby G F l M r)
    (x : V) (s : u.Slot) (z z' : V → u.Slot) (e : ∀ y ∈ ball F r x, z y = z' y) :
    C.fails G l M ω x s z = C.fails G l M ω x s z' := by
  let q := l x + s.2.val
  have cost : (∑ y ∈ above G l x q, u.price s.1 l M ω q y (z y)) =
      ∑ y ∈ above G l x q, u.price s.1 l M ω q y (z' y) := by
    refine sum_congr rfl fun y m => ?_
    obtain ⟨n,a⟩ := mem_filter.mp m
    have w := mem_upper.mp n
    by_cases b : l y ≤ q + M
    · have top := s.2.isLt.trans_le (u.B_max s.1)
      have p := h.2 x y a (by unfold q at w; omega) (by unfold q at b; omega)
      rw [e y p]
    unfold price charge
    rw [if_neg (show ¬ l y + (z y).2.val - q ≤ M by omega),
      if_neg (show ¬ l y + (z' y).2.val - q ≤ M by omega)]
  have weights (j : Fin t) (w : V → ℝ) :
      (∑ y ∈ C.cell x s j, u.contribution s.1 l q w y (z y)) =
      ∑ y ∈ C.cell x s j, u.contribution s.1 l q w y (z' y) := by
    exact sum_congr rfl fun y m => by rw [e y (h.1 x s j m)]
  unfold q at cost weights
  simp only [fails,costly,cellFails,excessive,cost,weights]

end
end AHC.Schedule
