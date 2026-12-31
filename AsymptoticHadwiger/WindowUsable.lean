import AsymptoticHadwiger.WindowTests

namespace AHC.Schedule
open Finset Filter Real
noncomputable section
variable (u : Schedule) (i : Fin u.L) {x y j k n m : ℕ} {a b ε : ℝ}

open Levels
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : V → ℕ} {D t : ℕ} {v w : V}

def usable (G : SimpleGraph V) (l : V → ℕ) (t : ℕ) (v : V) : Finset (Fin u.L) :=
  univ.filter fun i => ((u.test i G l v).card:ℝ) ≤ u.τ*t

theorem allowance : 1+u.ξ ≤ u.ε*u.L*u.τ := by
  have a := u.pos
  have b := u.positive
  have p : 0 < u.τ := by unfold τ; positivity
  have h : 10 ≤ u.L*(u.ε*u.τ) :=
    (div_le_iff₀ (mul_pos b p)).mp (Nat.le_ceil _)
  linarith only [h,u.small]

theorem usable_size (z : u.Spaced) (level : Levelled (u.scales D) G l t) (tp : 0 < t)
    (v : V) : (1-u.ε)*u.L ≤ ((u.usable G l t v).card:ℝ) := by
  let A := u.usable G l t v
  have s : univ \ A ⊆ univ := sdiff_subset
  have a : ((univ \ A).card:ℝ)*(u.τ*t) ≤ (1+u.ξ)*t := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (u.test_total z level v)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (by intros; positivity))
    apply sum_le_sum
    intro i m
    exact le_of_not_ge fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ i,h⟩)
  have xp := u.pos
  have p : 0 < u.τ*t := by unfold τ; positivity
  have b : ((univ \ A).card:ℝ) ≤ u.ε*u.L := by
    apply le_of_mul_le_mul_right _ p
    apply a.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right u.allowance (Nat.cast_nonneg t)
  have eq := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ,Fintype.card_fin] at eq
  have e := congrArg (Nat.cast : ℕ → ℝ) eq
  rw [Nat.cast_add] at e
  change _ ≤ (A.card:ℝ)
  linarith only [b,e]

def offsets : Finset (Fin (u.B i)) := univ.filter fun j => u.delay i ≤ j.val

theorem offsets_size : (u.offsets i).card = u.B i - u.delay i := by
  rw [← Nat.card_Ico]
  refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
  · intro j m
    exact mem_Ico.mpr ⟨(mem_filter.mp m).2,j.isLt⟩
  intro n m
  obtain ⟨a,b⟩ := mem_Ico.mp m
  exact ⟨⟨n,b⟩,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩

theorem offsets_lower : (1-2*u.ε)*u.B i ≤ ((u.offsets i).card:ℝ) := by
  rw [offsets_size,Nat.cast_sub (u.delay_lt i).le]
  linarith only [u.delay_high i]

end
end AHC.Schedule
