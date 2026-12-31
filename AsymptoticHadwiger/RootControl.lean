import AsymptoticHadwiger.RootOrder
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

variable {A : Finset (Roots S t)}

def incidence (G : SimpleGraph V) (S : Finset V) (t : ℕ) (v : V) : Roots S t → ℝ
  | .inl j => if G.Adj v j.val then 1 else 0
  | .inr _ => 0

def frequency (G : SimpleGraph V) (S : Finset V) (t : ℕ) (v : V) : ℝ :=
  (earlier G S v).card / (t:ℝ)

theorem incidence_mean (G : SimpleGraph V) (S : Finset V) (ht : 0 < t) (v : V) :
    ∑ j, incidence G S t v j = t * frequency G S t v := by
  have eq : incidence G S t v = rootWeight G S t (fun _ => 1) {v} := by
    funext j
    cases j <;> simp only [rootWeight,incidence,sum_singleton]
  rw [eq,root_sum,sum_singleton,mul_one,frequency,mul_div_cancel₀ _ (by positivity)]

theorem frequency_bounds (G : SimpleGraph V) (ht : 0 < t) (size : S.card ≤ t)
    (v : V) (j : Roots S t) :
    -1 ≤ frequency G S t v - incidence G S t v j ∧
      frequency G S t v - incidence G S t v j ≤ 1 := by
  have b : ((earlier G S v).card:ℝ) ≤ t :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans size)
  have upper : frequency G S t v ≤ 1 := (div_le_one (by positivity : (0:ℝ) < t)).mpr b
  have lower : 0 ≤ frequency G S t v := by unfold frequency; positivity
  have unit : incidence G S t v j = 0 ∨ incidence G S t v j = 1 := by
    cases j with
    | inr j => exact Or.inl rfl
    | inl j => simp only [incidence]; split <;> simp
  rcases unit with h|h <;> constructor <;> linarith

theorem incident_sum (G : SimpleGraph V) (w : V → ℝ) (I : Finset V) (A : Finset (Roots S t)) :
    ∑ j ∈ A, rootWeight G S t w I j =
    ∑ v ∈ I, (∑ j ∈ A, incidence G S t v j) * w v := by
  simp only [sum_mul]
  rw [sum_comm (s:=I)]
  apply sum_congr rfl
  intro j _
  cases j <;> simp [rootWeight,incidence,ite_mul]

/-- Vertexwise discrepancy bounds work for every eligible set, including
one chosen after all the preceding roots have been revealed. -/
theorem remaining_average (ht : 0 < t) (hd : 0 < ξ) (sub : I ⊆ X)
    (nonneg : ∀ v ∈ I, 0 ≤ w v) (weight : ∑ v ∈ I, w v ≤ 2)
    (big : ξ*t ≤ (A.card:ℝ))
    (near : ∀ v ∈ X, |deviation (incidence G S t) (frequency G S t) A v| < ξ^2*t/2) :
    |(∑ j ∈ A, rootWeight G S t w I j) -
      A.card*((∑ j, rootWeight G S t w I j)/t)| ≤ A.card*ξ := by
  have e : (∑ j, rootWeight G S t w I j)/t = ∑ v ∈ I, frequency G S t v * w v := by
    rw [root_sum,div_eq_mul_inv,sum_mul]
    refine sum_congr rfl (fun v _ => ?_)
    unfold frequency
    ring
  rw [e,incident_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ v ∈ I, ξ^2*t/2 * w v := by
      refine sum_le_sum ?_
      intro v m
      have a := (near v (sub m)).le
      rw [deviation,sum_sub_distrib,sum_const,nsmul_eq_mul] at a
      rw [← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (nonneg v m)]
      exact mul_le_mul_of_nonneg_right a (nonneg v m)
    _ ≤ A.card*ξ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left weight (by positivity : 0 ≤ ξ^2*t/2),
        mul_le_mul_of_nonneg_right big hd.le]
end
end AHC.Earlier
