import AsymptoticHadwiger.CellPruning
import AsymptoticHadwiger.LocalSteps

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local

def disk (G : SimpleGraph V) (H : Finset V) (x : V) (r : ℕ) :=
  H.filter fun y => ∃ n ≤ r, Steps G (↑H : Set V) n x y

theorem mem_disk : y ∈ disk G H x r ↔ y ∈ H ∧ ∃ n ≤ r, Steps G (↑H : Set V) n x y :=
  mem_filter

theorem centre (G : SimpleGraph V) (h : x ∈ H) (r : ℕ) : x ∈ disk G H x r :=
  mem_disk.mpr ⟨h,0,Nat.zero_le _,.nil⟩

theorem disk_sub (G : SimpleGraph V) (H : Finset V) (x : V) (r : ℕ) : disk G H x r ⊆ H :=
  filter_subset _ _

theorem disk_mono (G : SimpleGraph V) (H : Finset V) (x : V) (l : r ≤ s) :
    disk G H x r ⊆ disk G H x s := by
  intro y m
  obtain ⟨b,n,a,p⟩ := mem_disk.mp m
  exact mem_disk.mpr ⟨b,n,a.trans l,p⟩

theorem disk_step (m : y ∈ disk G H x r) {w : V} (a : w ∈ H) (e : G.Adj y w) :
    w ∈ disk G H x (r+1) := by
  obtain ⟨b,n,l,p⟩ := mem_disk.mp m
  exact mem_disk.mpr ⟨a,n+1,Nat.succ_le_succ l,p.append (.cons b e .nil)⟩

variable [DecidableEq V]

omit [DecidableEq V] in
theorem disk_zero (G : SimpleGraph V) (m : x ∈ H) : disk G H x 0 = {x} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr (centre G m 0))
  intro y a
  obtain ⟨_,n,l,p⟩ := mem_disk.mp a
  obtain rfl := Nat.eq_zero_of_le_zero l
  cases p
  exact mem_singleton_self _

theorem disk_upper (h : Bounded G H D) (d : 0 ≤ D) (r : ℕ) (m : x ∈ H) :
    ((disk G H x r).card:ℝ) ≤ (1+D)^r := by
  induction r generalizing x with
  | zero => simp [disk_zero G m]
  | succ r ih =>
    let A := H.filter (G.Adj x)
    have sub : disk G H x (r+1) ⊆ insert x (A.biUnion fun y => disk G H y r) := by
      intro y a
      obtain ⟨b,n,l,p⟩ := mem_disk.mp a
      cases p with
      | nil => exact mem_insert_self _ _
      | @cons _ v w n _ e q =>
        exact mem_insert_of_mem (mem_biUnion.mpr
          ⟨v,mem_filter.mpr ⟨q.start b,e⟩,mem_disk.mpr ⟨b,n,by omega,q⟩⟩)
    have count := (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right card_biUnion_le 1))
    have one := one_le_pow₀ (n := r) (le_add_of_nonneg_right d : 1 ≤ 1+D)
    have total : (∑ y ∈ A, ((disk G H y r).card:ℝ)) ≤ D*(1+D)^r := by
      refine (sum_le_sum fun y a => ih (mem_filter.mp a).1).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h x m) (by positivity)
    have l : ((disk G H x (r+1)).card:ℝ) ≤ (∑ y ∈ A, ((disk G H y r).card:ℝ)) + 1 := by
      exact_mod_cast count
    rw [pow_succ]
    linarith only [one,total,l]

omit [DecidableEq V] in
theorem cross_shrink (s : T ⊆ Y) (all : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → y ∈ T) :
    cross G X Y = cross G X T := by
  refine sum_congr rfl fun x m => ?_
  have eq : Y.filter (G.Adj x) = T.filter (G.Adj x) := by
    refine Subset.antisymm ?_ (filter_subset_filter _ s)
    intro y a
    obtain ⟨b,e⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨all x m y b e,e⟩
  simp only [degreeIn,eq]

theorem disk_boundary (h : Bounded G H D) (x : V) (r : ℕ) :
    cross G (disk G H x r) (H \ disk G H x r) ≤
      D * (((disk G H x (r+1)).card:ℝ) - (disk G H x r).card) := by
  let X := disk G H x r
  let T := disk G H x (r+1)
  have sub : T \ X ⊆ H \ X := sdiff_subset_sdiff (disk_sub _ _ _ _) (Subset.refl _)
  have e : cross G X (H \ X) = cross G X (T \ X) := by
    apply cross_shrink sub
    intro v m w a g
    obtain ⟨b,n⟩ := mem_sdiff.mp a
    exact mem_sdiff.mpr ⟨disk_step m b g,n⟩
  have l : X ⊆ T := disk_mono _ _ _ (Nat.le_succ r)
  rw [e,cross_swap]
  have card : ((T \ X).card:ℝ) = (T.card:ℝ) - X.card := by linarith only [complement l]
  change _ ≤ D*((T.card:ℝ) - X.card)
  rw [← card]
  exact h.cut (sub.trans sdiff_subset) (disk_sub _ _ _ _)

end
end AHC.Cells
