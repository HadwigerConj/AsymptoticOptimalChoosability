import AsymptoticHadwiger.Restoration
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

variable {R : Type} [Fintype R] {r : ℝ} {f : V → ℝ} {level : R → ℝ}

/-- Group creation times are distinct, so each decrease of the
eventual level can be charged to the corresponding position once. -/
theorem level_charge (num : Fintype.card R = t)
    (large : ∀ j, r ≤ level j) (stamp : V → R) (unique : Set.InjOn stamp ↑S)
    (started : ∀ v ∈ S, f v = level (stamp v)) :
    (∑ v ∈ S, (f v-r)) ≤ (∑ j, (level j-1)) - t*(r-1) := by
  calc
    _ = ∑ j ∈ S.image stamp, (level j-r) := by
      rw [sum_image unique]
      exact sum_congr rfl fun v m => by rw [started v m]
    _ ≤ ∑ j, (level j-r) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sub_nonneg.mpr (large j)
    _ = _ := by
      rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,num,nsmul_eq_mul,
        nsmul_eq_mul]
      ring

theorem Restoration.account [Fintype V] [DecidableEq V]
    (a : Restoration G S E w f r)
    (test : objective S 2 (fun v => restored S w f r v / r) ≤ (L+ξ)*t)
    (hd : 0 < ξ) (hL : 2 ≤ L) (num : Fintype.card R = t)
    (large : ∀ j, r ≤ level j) (stamp : V → R) (unique : Set.InjOn stamp ↑S)
    (started : ∀ v ∈ S, f v = level (stamp v))
    (selected : L*(∑ j, (level j-1)) - 10*ξ*t ≤ ∑ v ∈ S, w v)
    {total : ℝ} (loss : total ≤ (∑ v ∈ univ \ S, w v) + (∑ v ∈ S, w v) + 8*ξ*t) :
    total ≤ (L+20*ξ)*t := by
  have charge := level_charge num large stamp unique started
  have nonneg : 0 ≤ ∑ v ∈ S, (f v-r) :=
    sum_nonneg fun v m => sub_nonneg.mpr ((large _).trans_eq (started v m).symm)
  have lower : (∑ v ∈ S, w v) - (∑ v ∈ S, (f v-r)) ≤
      ∑ v ∈ S, max 0 (w v+r-f v) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun v _ => le_max_of_le_right (by linarith)
  have scaled := (mul_le_mul_of_nonneg_right hL nonneg).trans
    (mul_le_mul_of_nonneg_left charge (by linarith))
  linarith only [scaled,lower,selected,loss,a.cost_bound test,
    mul_le_mul_of_nonneg_left a.cap (by positivity : 0 ≤ ξ*t)]
end
end AHC.Earlier
