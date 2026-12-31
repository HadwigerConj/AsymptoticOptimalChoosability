import AsymptoticHadwiger.WindowSpacing

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

def delay := ⌈u.ε*u.B i⌉₊

theorem delay_low : 100 ≤ u.ε*(u.B i:ℝ) := by
  have z : 100/u.ε ≤ u.B i := (Nat.le_ceil _).trans (Nat.cast_le.mpr (u.B_min i))
  exact (div_le_iff₀' u.positive).mp z

theorem delay_min : 2 ≤ u.delay i := by
  have h := (u.delay_low i).trans (Nat.le_ceil _)
  exact_mod_cast (show (2:ℝ) ≤ (u.delay i:ℝ) from le_trans (by norm_num) h)

theorem delay_high : (u.delay i:ℝ) ≤ 2*u.ε*u.B i := by
  have p := u.positive
  have h := Nat.ceil_lt_add_one (show 0 ≤ u.ε*u.B i by positivity)
  unfold delay
  linarith only [h,u.delay_low i]

theorem delay_lt : u.delay i < u.B i := by
  have z : 2*u.ε < 1 := by unfold ε; linarith only [u.small]
  have b : (0:ℝ) < u.B i := by exact_mod_cast u.B_pos i
  exact_mod_cast (u.delay_high i).trans_lt (mul_lt_of_lt_one_left b z)

def test (G : SimpleGraph V) (l : V → ℕ) (v : V) :=
  univ.filter fun w => G.Adj v w ∧ l v + u.delay i ≤ l w ∧ l w ≤ l v + u.B i + u.H i

theorem test_sub (G : SimpleGraph V) (l : V → ℕ) (v : V) :
    u.test i G l v ⊆ (upper l (l v+2)).filter (G.Adj v) := by
  intro w m
  obtain ⟨_,e,a,_⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_upper.mpr ((Nat.add_le_add_left (u.delay_min i) _).trans a),e⟩

theorem test_disjoint (z : u.Spaced) (G : SimpleGraph V) (l : V → ℕ) (v : V)
    (i j : Fin u.L) (a : i < j) : Disjoint (u.test i G l v) (u.test j G l v) := by
  have h : u.B i + u.H i < u.delay j := by
    exact_mod_cast (z i j a).trans_le (Nat.le_ceil (u.ε*u.B j))
  apply disjoint_left.mpr
  intro w m n
  have b := (mem_filter.mp m).2.2.2
  have c := (mem_filter.mp n).2.2.1
  omega

theorem test_total (z : u.Spaced) (level : Levelled (u.scales D) G l t) (v : V) :
    ∑ i, ((u.test i G l v).card:ℝ) ≤ (1+u.ξ)*t := by
  have pair : Set.PairwiseDisjoint (↑(univ : Finset (Fin u.L))) (fun i => u.test i G l v) := by
    intro i _ j _ n
    rcases lt_or_gt_of_ne n with a|a
    · exact u.test_disjoint z G l v i j a
    exact (u.test_disjoint z G l v j i a).symm
  apply le_trans _ (level.single v)
  rw [← Nat.cast_sum,← card_biUnion pair]
  exact Nat.cast_le.mpr (card_le_card
    (biUnion_subset.mpr fun i _ => u.test_sub i G l v))

end
end AHC.Schedule
