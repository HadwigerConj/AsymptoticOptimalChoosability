import AsymptoticHadwiger.CellWeights
import Mathlib.Data.Int.Interval

namespace AHC.Cells
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Real
variable {w : V → ℝ} {q : ℝ} {J : ℕ} {i j k : ℤ}

def weight (H : Finset V) (w : V → ℝ) := ∑ v ∈ H, w v

structure Groups (S : Finset V) (w : V → ℝ) (f : V → ℤ) (q : ℝ) (J : ℕ) : Prop where
  pos : ∀ v ∈ S, 0 < w v
  within : ∀ x ∈ S, ∀ y ∈ S, f x = f y → w x ≤ q^J*w y
  across : ∀ x ∈ S, ∀ y ∈ S, f x < f y → q*w x ≤ w y

theorem residue (f : V → ℤ) (H : Finset V) (w : V → ℝ) (p : 0 < J) :
    ∃ k : ℤ, 0 ≤ k ∧ k < J ∧ weight (H.filter fun v => f v % J = k) w ≤ weight H w/J := by
  let R := Ico (0:ℤ) J
  have l : 0 < (J:ℤ) := by exact_mod_cast p
  have maps (v : V) (_ : v ∈ H) : f v % J ∈ R :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ l.ne',Int.emod_lt_of_pos _ l⟩
  let g (k : ℤ) := weight (H.filter fun v => f v % J = k) w
  obtain ⟨k,b,h⟩ := exists_min_image R g ⟨0,mem_Ico.mpr ⟨le_rfl,l⟩⟩
  have avg := sum_le_sum (fun i m => h i m)
  have eq : ∑ i ∈ R, g i = weight H w := sum_fiberwise_of_maps_to maps w
  have count : R.card = J := by simp [R]
  rw [sum_const,nsmul_eq_mul,count,eq,mul_comm] at avg
  exact ⟨k,(mem_Ico.mp b).1,(mem_Ico.mp b).2,(le_div_iff₀ (by exact_mod_cast p : 0 < (J:ℝ))).mpr avg⟩

variable [DecidableEq V]

theorem group_weights (p : 0 < J) (h : 1 < q) (w : V → ℝ) (pos : ∀ v ∈ H, 0 < w v) :
    ∃ S ⊆ H, weight H w - weight S w ≤ weight H w/J ∧ ∃ f, Groups S w f q J := by
  let g (v : V) := group q (w v)
  obtain ⟨k,lo,hi,small⟩ := residue g H w p
  let D := H.filter fun v => g v % J = k
  let S := H \ D
  have sub : D ⊆ H := filter_subset _ _
  have s : S ⊆ H := sdiff_subset
  have nz (v) (m : v ∈ S) : g v % J ≠ k :=
    fun e => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨s m,e⟩)
  refine ⟨S,s,?_,fun v => blockIndex J (g v) k,fun _ m => pos _ (s m),?_,?_⟩
  · have eq : weight S w + weight D w = weight H w := sum_sdiff sub
    change weight D w ≤ _ at small
    linarith only [eq,small]
  · intro x a y b e
    exact group_ratio h (pos x (s a)) (pos y (s b)) (same_block p e)
  · intro x a y b e
    exact group_gap h (pos x (s a)) (pos y (s b)) (different_blocks p lo hi (nz y b) e)

end
end AHC.Cells
