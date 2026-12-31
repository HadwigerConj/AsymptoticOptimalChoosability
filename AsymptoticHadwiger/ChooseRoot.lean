import AsymptoticHadwiger.RootPotential
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V R : Type} {X : Finset V} {A : Finset R} {j : R} {v : V} {p : V → ℝ}
  {f : V → R → ℝ} {B ξ L : ℝ} {t : ℕ}

/-- Choose a root by subtracting the change in potential from
the scaled reward. The potential losses telescope. -/
theorem choose_root (ne : A.Nonempty)
    (bound : ∀ v ∈ X, ∀ j ∈ A, -1 ≤ p v - f v j ∧ p v - f v j ≤ 1)
    {reward : R → ℝ} {target : ℝ} (pos : 0 < B)
    (avg : A.card * target ≤ ∑ j ∈ A, reward j) :
    ∃ j ∈ A, potential f p X (A.erase j) - potential f p X A ≤ B*(reward j - target) := by
  by_contra! h
  have c := sum_lt_sum_of_nonempty ne h
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_sub_distrib] at c
  linarith only [c,mul_nonneg pos.le (sub_nonneg.mpr avg),potential_average bound]

theorem potential_start [Fintype R] (p0 : ∀ v ∈ X, ∑ j, f v j = Fintype.card R * p v) :
    potential f p X univ = 16*X.card*(Fintype.card R:ℝ)^2 := by
  have d (v) (m : v ∈ X) : deviation f p univ v = 0 := by
    rw [deviation,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,p0 v m,sub_self]
  unfold potential
  rw [sum_congr rfl (g:=fun _ => (4*(Fintype.card R:ℝ))^2)
    (fun v h => by rw [d v h,card_univ]; ring),sum_const,nsmul_eq_mul]
  ring

theorem deviation_limit (m : v ∈ X) {b : ℝ} (pos : 0 < b)
    (limit : potential f p X A < b^4) :
    |deviation f p A v| < b := by
  have s := single_le_sum (f:=fun u => (deviation f p A u ^ 2 + 4*A.card)^2)
    (fun _ _ => sq_nonneg _) m
  have l : |deviation f p A v|^4 ≤ potential f p X A := by
    apply le_trans _ s
    rw [show 4 = 2*2 from rfl,pow_mul,sq_abs]
    exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
  exact lt_of_not_ge fun n => (l.trans_lt limit).not_ge (pow_le_pow_left₀ pos.le n 4)

theorem choose_bounded (ne : A.Nonempty)
    (bound : ∀ v ∈ X, ∀ j ∈ A, -1 ≤ p v - f v j ∧ p v - f v j ≤ 1)
    {reward : R → ℝ} {target : ℝ} (pos : 0 < B)
    (avg : A.card * target ≤ ∑ j ∈ A, reward j)
    (range : ∀ j ∈ A, reward j ≤ 2) (ok : 0 ≤ target)
    {C : ℝ} (inv : potential f p X A + 2*B*A.card ≤ C) :
    ∃ j ∈ A, potential f p X (A.erase j) + 2*B*(A.erase j).card ≤ C ∧
      potential f p X (A.erase j) - potential f p X A ≤ B*(reward j - target) := by
  obtain ⟨j,m,k⟩ := choose_root ne bound pos avg
  refine ⟨j,m,?_,k⟩
  rw [card_erase_of_mem m,Nat.cast_sub (card_pos.mpr ne),Nat.cast_one]
  linarith only [inv,k,mul_nonneg pos.le ok,mul_le_mul_of_nonneg_left (range j m) pos.le]
end
end AHC.Earlier
