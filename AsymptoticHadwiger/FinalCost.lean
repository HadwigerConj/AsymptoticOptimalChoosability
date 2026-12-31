import AsymptoticHadwiger.SearchRates
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

open Real Filter

def exclusionCost (q : ℝ) (E : Multiset (Finset V)) :=
  (E.map fun I => q^(I.card-1)).sum

@[simp] theorem cost_cons (q : ℝ) (I : Finset V) (E : Multiset (Finset V)) :
    exclusionCost q (I ::ₘ E) = q^(I.card-1) + exclusionCost q E := by
  simp [exclusionCost]

theorem cost_compare {b : ℝ} (ht : 1 ≤ (t:ℝ)) (hb : b ≤ 13/500)
    (size : ∀ I ∈ E, 2 ≤ I.card) :
    AHC.cost t E ≤ (t:ℝ)^(-(1:ℝ)/250) * exclusionCost ((t:ℝ)^(-b)) E := by
  have pos := zero_lt_one.trans_le ht
  induction E using Multiset.induction_on with
  | empty => simp [AHC.cost,exclusionCost]
  | @cons I E ih =>
    have n := size I (Multiset.mem_cons_self _ _)
    have k : 2 ≤ (I.card:ℝ) := by exact_mod_cast n
    have bound : (t:ℝ)^(-(0.03:ℝ)*(I.card-1:ℝ)) ≤
        (t:ℝ)^(-(1:ℝ)/250) * ((t:ℝ)^(-b))^(I.card-1) := by
      rw [← rpow_mul_natCast pos.le,← rpow_add pos,Nat.cast_sub (by omega : 1 ≤ I.card),Nat.cast_one]
      apply rpow_le_rpow_of_exponent_le ht
      linarith only [k,mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ (I.card:ℝ)-1)]
    rw [cost_cons,mul_add]
    simpa only [AHC.cost,Multiset.map_cons,Multiset.sum_cons] using add_le_add bound (ih (fun J m => size J (Multiset.mem_cons_of_mem m)))

theorem final_cost {η : ℝ} (he : 2*η < 1/100000) :
    ∀ᶠ t : ℕ in atTop, ∀ {V : Type} {E : Multiset (Finset V)} {b : ℝ}, b ≤ 13/500 →
    (∀ I ∈ E, 2 ≤ I.card ∧ I.card ≤ ⌈(t:ℝ)^(2*η)⌉₊) →
    exclusionCost ((t:ℝ)^(-b)) E ≤ 3*t →
    (∀ I ∈ E, 2 ≤ I.card ∧ (I.card:ℝ) ≤ (t:ℝ)^(0.00001:ℝ)) ∧
    AHC.cost t E ≤ 2*t := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop 1,
    lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/250)).eventually_ge_atTop 2),
    lim.eventually ((tendsto_rpow_atTop (by linarith : (0:ℝ) < 0.00001-2*η)).eventually_ge_atTop 2),
    lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00001)).eventually_ge_atTop 2)]
    with t ht b h k
  intro V E u hu size budget
  have pos : 0 < (t:ℝ) := zero_lt_one.trans_le ht
  constructor
  · intro I m
    refine ⟨(size I m).1,(Nat.cast_le.mpr (size I m).2).trans ?_⟩
    have le := Nat.ceil_lt_add_one (by positivity : 0 ≤ (t:ℝ)^(2*η))
    have g := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^(2*η))
    rw [← rpow_add pos,sub_add_cancel] at g
    linarith only [le,g,k]
  refine (cost_compare ht hu (fun I m => (size I m).1)).trans ?_
  rw [neg_div,rpow_neg pos.le,inv_mul_le_iff₀ (by positivity : 0 < (t:ℝ)^((1:ℝ)/250))]
  linarith only [budget,mul_le_mul_of_nonneg_right b pos.le,pos]
end
end AHC.Earlier
