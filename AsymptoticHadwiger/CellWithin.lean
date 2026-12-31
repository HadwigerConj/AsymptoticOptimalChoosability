import AsymptoticHadwiger.CellGroups
import AsymptoticHadwiger.CellMerge

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable [DecidableEq V] {f : V → ℤ} {c l : V → V} {w : V → ℝ} {q : ℝ} {J : ℕ}

def fibre (S : Finset V) (f : V → ℤ) (k : ℤ) := S.filter fun v => f v = k

def internalRow (G : SimpleGraph V) (S : Finset V) (c : V → V) (f : V → ℤ) (x : V) :=
  row G (fibre S f (f x)) c x

def Divides (G : SimpleGraph V) (H : Finset V) (a p : ℝ) :=
  ∀ S ⊆ H, ∃ c, Small S c a ∧ cost G S c ≤ p*S.card

theorem Divides.by_group (div : Divides G H a p) (s : S ⊆ H) (f : V → ℤ) :
    ∃ c, Small S c a ∧ ∀ k, cost G (fibre S f k) c ≤ p*(fibre S f k).card := by
  choose g small cheap using fun k => div (fibre S f k) ((filter_subset _ _).trans s)
  let c (x : V) := g (f x) x
  have closed (x) (m : x ∈ S) : c x ∈ fibre S f (f x) :=
    (small (f x)).label x (mem_filter.mpr ⟨m,rfl⟩)
  refine ⟨c,⟨fun x m => (mem_filter.mp (closed x m)).1,?_⟩,?_⟩
  · intro x m
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      ((small (f x)).size x (mem_filter.mpr ⟨m,rfl⟩))
    intro y hy
    obtain ⟨b,e⟩ := mem_filter.mp hy
    have l : f y = f x := by
      have t := (mem_filter.mp (closed y b)).2
      rw [← e] at t
      exact t.symm.trans (mem_filter.mp (closed x m)).2
    change g (f x) x = g (f y) y at e
    rw [l] at e
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨b,l⟩,e⟩
  intro k
  refine le_trans (le_of_eq ?_) (cheap k)
  apply sum_congr rfl
  intro x m
  have eq : row G (fibre S f k) c x = row G (fibre S f k) (g k) x := by
    apply filter_congr
    intro y b
    simp only [c,(mem_filter.mp m).2,(mem_filter.mp b).2]
  rw [eq]

theorem Groups.block_cost (h : Groups S w f q J) (nn : 0 ≤ p) (u : 0 ≤ q) (k : ℤ)
    (low : cost G (fibre S f k) c ≤ p*(fibre S f k).card) :
    (∑ x ∈ fibre S f k, w x * ((internalRow G S c f x).card:ℝ)) ≤
      q^J*p*weight (fibre S f k) w := by
  let B := fibre S f k
  change (∑ x ∈ B, _) ≤ q^J*p*weight B w
  rcases B.eq_empty_or_nonempty with e|m
  · simp [e,weight]
  obtain ⟨y,v,minimal⟩ := exists_min_image B w m
  obtain ⟨b,l⟩ := mem_filter.mp v
  have pos := h.pos y b
  have base : (B.card:ℝ)*w y ≤ weight B w := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum minimal
  calc
    _ ≤ ∑ x ∈ B, q^J*w y*((row G B c x).card:ℝ) := by
      apply sum_le_sum
      intro x a
      obtain ⟨z,e⟩ := mem_filter.mp a
      rw [internalRow,e]
      exact mul_le_mul_of_nonneg_right (h.within x z y b (e.trans l.symm)) (Nat.cast_nonneg _)
    _ = q^J*w y*cost G B c := (mul_sum _ _ _).symm
    _ ≤ q^J*w y*(p*B.card) := mul_le_mul_of_nonneg_left low (by positivity)
    _ = q^J*p*(B.card*w y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left base (by positivity)

theorem Groups.cost (h : Groups S w f q J) (nn : 0 ≤ p) (u : 0 ≤ q)
    (low : ∀ k, Cells.cost G (fibre S f k) c ≤ p*(fibre S f k).card) :
    (∑ x ∈ S, w x * ((internalRow G S c f x).card:ℝ)) ≤ q^J*p*weight S w := by
  have maps (v) (m : v ∈ S) : f v ∈ S.image f := mem_image_of_mem f m
  rw [weight,← sum_fiberwise_of_maps_to maps,← sum_fiberwise_of_maps_to maps w,mul_sum]
  exact sum_le_sum fun i _ => h.block_cost nn u i (low i)

end
end AHC.Cells
