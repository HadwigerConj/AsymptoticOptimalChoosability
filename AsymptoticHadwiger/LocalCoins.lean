import AsymptoticHadwiger.Coins

namespace AHC.Local
open Finset Coin
noncomputable section

variable {ι : Type} [DecidableEq ι] {A B : Finset ι} {p : ι → ℝ}

/-- Restricting the independent coins to a subfamily preserves their law. -/
theorem restrict (s : B ⊆ A) (p : ι → ℝ) (f : Finset ι → ℝ) :
    avg A p (fun S => f (S ∩ B)) = avg B p f := by
  induction A using Finset.induction_on generalizing B f with
  | empty => simp [subset_empty.mp s]
  | @insert i A hi ih =>
    rw [avg_insert hi]
    by_cases m : i ∈ B
    · have b : B.erase i ⊆ A := by
        intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        exact (mem_insert.mp (s mem)).resolve_left ne
      have e : avg A p (fun S => f (S ∩ B)) = avg (B.erase i) p f := by
        rw [← ih b]
        apply sum_congr rfl
        intro S hS
        have no := notMem_of_mem_powerset_of_notMem hS hi
        have : S ∩ B = S ∩ B.erase i := by
          ext j
          by_cases eq : j = i
          · simp [eq,no]
          simp [eq]
        simp only [this]
      have t : ∀ S : Finset ι, insert i S ∩ B = insert i (S ∩ B.erase i) := by
        intro S
        ext j
        by_cases eq : j = i
        · simp [eq,m]
        simp [eq]
      simp only [t,e]
      rw [ih b (fun S => f (insert i S)),← avg_insert (notMem_erase i B),insert_erase m]
    · have b : B ⊆ A := fun j hj => (mem_insert.mp (s hj)).resolve_left
        (fun e => m (e ▸ hj))
      have t : ∀ S : Finset ι, insert i S ∩ B = S ∩ B := by
        intro S
        ext j
        by_cases eq : j = i
        · simp [eq,m]
        simp [eq]
      simp only [t,ih b f]
      ring

/-- The chance that one specified coin is the sole head in B. -/
theorem sole (s : B ⊆ A) (p : ι → ℝ) {i : ι} (m : i ∈ B) :
    avg A p (fun S => if S ∩ B = {i} then 1 else 0) =
      p i * ∏ j ∈ B.erase i, (1-p j) := by
  rw [restrict s p (fun S => if S = {i} then 1 else 0)]
  have h : ({i} : Finset ι) ∈ B.powerset := mem_powerset.mpr (singleton_subset_iff.mpr m)
  simp only [avg,mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos h]
  unfold weight
  rw [← mul_prod_erase B _ m,if_pos (mem_singleton_self _)]
  congr 1
  exact prod_congr rfl fun _ j => if_neg (mt mem_singleton.mp (mem_erase.mp j).1)

theorem sole_lower (s : B ⊆ A) (v : Valid A p) {i : ι} (m : i ∈ B) :
    p i * (∏ j ∈ B, (1-p j)) ≤ avg A p (fun S => if S ∩ B = {i} then 1 else 0) := by
  rw [sole s p m, ← mul_prod_erase B (fun j => 1-p j) m]
  apply mul_le_mul_of_nonneg_left _ (v i (s m)).1
  exact mul_le_of_le_one_left (prod_nonneg fun j hj =>
    sub_nonneg.mpr (v _ (s (mem_erase.mp hj).2)).2) (sub_le_self _ (v i (s m)).1)

omit [DecidableEq ι] in
theorem all_tails (v : Valid B p) :
    1 - ∑ j ∈ B, p j ≤ ∏ j ∈ B, (1-p j) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B h ih =>
    have a := v i (mem_insert_self i B)
    have b := v.sub (subset_insert i B)
    rw [sum_insert h,prod_insert h]
    exact le_trans (by nlinarith only [mul_nonneg a.1 (sum_nonneg fun j m => (b j m).1)])
      (mul_le_mul_of_nonneg_left (ih b) (sub_nonneg.mpr a.2))

end
end AHC.Local
