import AsymptoticHadwiger.EarlierRelabelling
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {X S Y I : Finset V} {E : Multiset (Finset V)}
  {t m : ℕ} {L ξ r : ℝ} {z : V → ℝ} (e : V ↪ ℕ)


def earlierCost (t : ℕ) (r : ℝ) (E : Multiset (Finset V)) :=
  (E.map fun J => (t:ℝ)^(-r*(J.card-1:ℝ)/40)).sum

theorem named_cost (t : ℕ) (sizes : ∀ I ∈ E, 2 ≤ I.card) (r : ℝ) :
    exclusionCost ((t:ℝ)^(-(r/40))) (E.map fun J => J.image e) = earlierCost t r E := by
  induction E using Multiset.induction_on with
  | empty => simp [exclusionCost,earlierCost]
  | @cons J E ih =>
    have k := sizes J (Multiset.mem_cons_self _ _)
    have step := ih (fun I h => sizes I (Multiset.mem_cons_of_mem h))
    rw [Multiset.map_cons,cost_cons,step,card_image_of_injective _ e.injective]
    simp only [earlierCost,Multiset.map_cons,Multiset.sum_cons]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg t),Nat.cast_sub (by omega : 1 ≤ J.card),Nat.cast_one]
    congr 2
    ring

theorem named_lengths (sizes : ∀ I ∈ E, 2 ≤ I.card ∧ I.card ≤ m) :
    ∀ J ∈ E.map (fun I => I.image e), 2 ≤ J.card ∧ J.card ≤ m := by
  intro J k
  obtain ⟨I,l,rfl⟩ := Multiset.mem_map.mp k
  rw [card_image_of_injective _ e.injective]
  exact sizes I l
end
end AHC.Earlier
