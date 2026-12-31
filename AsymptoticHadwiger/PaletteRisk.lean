import AsymptoticHadwiger.ColourRisk
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {q : ℝ} {E : Images} {C S Y J : Names} {x : ℕ} {f : ℕ → ℕ}

def bucket (Y : Names) (f : ℕ → ℕ) (i : ℕ) := Y.filter (fun v => f v = i)

def totalBill (q : ℝ) (C Y : Names) (f : ℕ → ℕ) (E : Images) :=
  ∑ i ∈ C, bill q (bucket Y f i) E

def riskSum (q : ℝ) (C Y : Names) (f : ℕ → ℕ) (E : Images) (x : ℕ) :=
  ∑ i ∈ C, risk q x (bucket Y f i) E

theorem riskSum_nn (hq : 0 ≤ q) (C Y : Names) (f : ℕ → ℕ) (E : Images) (x : ℕ) :
    0 ≤ riskSum q C Y f E x :=
  sum_nonneg fun _ _ => risk_nn hq _ _ _

theorem totalBill_nn (hq : 0 ≤ q) (C Y : Names) (f : ℕ → ℕ) (E : Images) :
    0 ≤ totalBill q C Y f E := sum_nonneg fun _ _ => bill_nn hq _ _

theorem exposure_bucket (hq : 0 ≤ q) (i : ℕ) (m : x ∈ J) :
    exposure q x (bucket Y f i) J ≤
      (if i ∈ J.image f then price q J else 0) + charge q (bucket Y f i) J := by
  let Q := bucket Y f i
  have nn : 0 ≤ (if i ∈ J.image f then price q J else 0) := by
    split
    · exact pow_nonneg hq _
    exact le_rfl
  by_cases hit : (J ∩ Q).Nonempty
  · rw [exposure,if_pos ⟨m,hit⟩]
    by_cases big : 2 ≤ (J ∩ Q).card
    · exact le_add_of_nonneg_of_le nn (by rw [charge,if_pos big])
    have k := card_sdiff_add_card_eq_card (show J ∩ Q ⊆ J from inter_subset_left)
    have eq : J \ (J ∩ Q) = J \ Q := by ext; simp
    rw [eq] at k
    have pos := card_pos.mpr hit
    obtain ⟨v,hv⟩ := hit
    obtain ⟨a,b⟩ := mem_inter.mp hv
    have u : i ∈ J.image f := mem_image.mpr ⟨v,a,(mem_filter.mp b).2⟩
    rw [if_pos u,show (bucket Y f i) = Q from rfl,show (J \ Q).card = J.card - 1 by omega]
    exact le_add_of_nonneg_right (charge_nn hq _ _)
  rw [exposure,if_neg (fun h => hit h.2)]
  exact add_nonneg nn (charge_nn hq _ _)

theorem exposure_upper (hq : 0 ≤ q) (sz : J.card ≤ p.R) (C Y : Names) (f : ℕ → ℕ) (x : ℕ) :
    (∑ i ∈ C, exposure q x (bucket Y f i) J) ≤
      if x ∈ J then p.R * price q J + ∑ i ∈ C, charge q (bucket Y f i) J else 0 := by
  split
  · rename_i m
    apply (sum_le_sum (s := C) (fun i _ => exposure_bucket (Y := Y) (f := f) hq i m)).trans
    rw [sum_add_distrib,sum_ite_mem,sum_const,nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card inter_subset_right).trans (card_image_le.trans sz))) (pow_nonneg hq _)) le_rfl
  · rename_i n
    simp [exposure,n]

theorem riskSum_upper (hq : 0 ≤ q) (sz : ∀ J ∈ E, J.card ≤ p.R)
    (C S Y : Names) (f : ℕ → ℕ) :
    ∑ x ∈ S, riskSum q C Y f E x ≤
      p.R * (loadOn q S E + totalBill q C Y f E) := by
  induction E using Multiset.induction_on with
  | empty => simp [riskSum,risk,totalBill,bill,loadOn,incidence]
  | cons J E ih =>
    have j := sz J (by simp)
    have b := ih (fun I h => sz I (Multiset.mem_cons_of_mem h))
    have a := sum_le_sum (s := S) (fun x _ => exposure_upper (p := p) hq j C Y f x)
    rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_add] at a
    have c : ((S ∩ J).card:ℝ) ≤ p.R :=
      Nat.cast_le.mpr ((card_le_card inter_subset_right).trans j)
    have n : 0 ≤ ∑ i ∈ C, charge q (bucket Y f i) J := sum_nonneg fun _ _ => charge_nn hq _ _
    rw [load_cons]
    simp only [riskSum,risk,totalBill,bill,Multiset.map_cons,Multiset.sum_cons,
      sum_add_distrib] at b ⊢
    linarith only [a,b,mul_le_mul_of_nonneg_right c n]

theorem Extremal.total_risk (h : Extremal p F U d) (s : S ⊆ d.live) (C Y : Names)
    (f : ℕ → ℕ) :
    ∑ x ∈ S, riskSum p.q C Y f d.E x ≤
      p.R * (S.card * p.ρ + totalBill p.q C Y f d.E) := by
  apply (riskSum_upper p.hq (fun J z => (h.images J z).2.2) C S Y f).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add _ le_rfl
  simpa [loadOn] using sum_le_sum (s := S) (fun _ u => h.low_incidence (s u))

end
end AHC.State
