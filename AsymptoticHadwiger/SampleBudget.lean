import AsymptoticHadwiger.SamplingRates
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}


def billTerm (q : ℝ) (E : Images) (J : Names) :=
  largePrice (1/q) J * degree q E J

theorem charge_exact (pq : 0 < q) (s : J ⊆ I) (big : 2 ≤ J.card) :
    q^(I.card-J.card) = largePrice (1/q) J * price q I := by
  have m := card_le_card s
  rw [largePrice,if_pos big,price,price,one_div,inv_pow,inv_mul_eq_div,
    eq_div_iff (pow_ne_zero _ pq.ne'),← pow_add]
  congr 1
  omega

theorem bill_le (pq : 0 < q) (S : Names) (E : Images) :
    bill q S E ≤ ∑ J ∈ S.powerset, billTerm q E J := by
  induction E using Multiset.induction_on with
  | empty => simp [bill,billTerm,degree]
  | cons I E ih =>
    have nn (J : Names) : 0 ≤ largePrice (1/q) J := by
      unfold largePrice price
      split <;> positivity
    have b : charge q S I ≤
        ∑ J ∈ S.powerset, largePrice (1/q) J * (if J ⊆ I then price q I else 0) := by
      have u (J : Names) (_ : J ∈ S.powerset) :
          0 ≤ largePrice (1/q) J * (if J ⊆ I then price q I else 0) :=
        mul_nonneg (nn J) (by unfold price; split <;> positivity)
      unfold charge
      split
      next big =>
        refine le_trans ?_ (single_le_sum u (mem_powerset.mpr
          (show I ∩ S ⊆ S from inter_subset_right)))
        rw [if_pos (show I ∩ S ⊆ I from inter_subset_left),
          ← charge_exact pq inter_subset_left big]
        have k := card_sdiff_add_card_inter I S
        rw [show (I \ S).card = I.card - (I ∩ S).card by omega]
      exact sum_nonneg u
    simp only [bill,billTerm,degree,Multiset.map_cons,Multiset.sum_cons,
      mul_add,sum_add_distrib] at ih ⊢
    exact add_le_add b ih

theorem pass_of_small (pq : 0 < q) (py : 0 < y) (size : S.card * (1/(q*y)) ≤ 1)
    (cost : (S.card:ℝ)^2 * (1/(q*y)) ≤ p.θ)
    (bound : ∀ J ⊆ S, 2 ≤ J.card → y^(J.card-1) * degree q E J ≤ 1) :
    Pass q p.θ E S := by
  intro T t big
  have z : 0 ≤ 1/(q*y) := by positivity
  have c : (T.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card t)
  have l := subset_price z ((mul_le_mul_of_nonneg_right c z).trans size)
  have g := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) c 2) z).trans cost
  have u : (2:ℝ) ≤ T.card := by exact_mod_cast big
  refine (bill_le pq T E).trans (le_trans (sum_le_sum ?_)
    (l.trans (g.trans (le_mul_of_one_le_right p.ht (by linarith)))))
  intro J m
  unfold billTerm
  by_cases b : 2 ≤ J.card
  · have k := bound J ((mem_powerset.mp m).trans t) b
    rw [largePrice,largePrice,if_pos b,if_pos b,price,price,
      show 1/(q*y) = (1/q)*(1/y) by field_simp,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact k
  simp [largePrice,b]
end
end AHC.State.Sample
