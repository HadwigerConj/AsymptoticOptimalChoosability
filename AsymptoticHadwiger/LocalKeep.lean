import AsymptoticHadwiger.LocalSlots
import AsymptoticHadwiger.CoinTail

namespace AHC.Local
open Finset Coin
noncomputable section

variable {ι : Type} [DecidableEq ι] {A B C : Finset ι} {p : ι → ℝ}
  {S : Finset (ℕ × ι)} {x y : ℕ × ι} {n : ℕ} {δ : ℝ}

theorem wins_sum (v : Valid A p) (s : B ⊆ A) (c : C ⊆ B)
    (lo : 0 ≤ 1-δ) (small : ∑ i ∈ B, p i ≤ δ)
    (E : Finset (ℕ × ι) → Prop)
    (good : ∀ S x, x ∈ slots n C → Wins S B x → E S) :
    (∑ x ∈ slots n C, p x.2 * (1-δ)^(x.1+1)) ≤ prob (slots n A) (rate p) E := by
  refine le_trans (sum_le_sum fun x m => win_bound v s lo small (slots_mono le_rfl c m)) ?_
  rw [← avg_sum _ _ (slots n C)
    (fun S x => if S ∩ slots (x.1+1) B = {x} then 1 else 0)]
  apply (valid_slots v).mono
  intro S _
  by_cases e : ∃ x ∈ slots n C, Wins S B x
  · obtain ⟨x,m,h⟩ := e
    have hx := h
    unfold Wins at hx
    rw [sum_eq_single_of_mem x m,flag_true (good S x m h),if_pos hx]
    exact fun y _ ne => if_neg fun a => ne ((show Wins S B y from a).unique h)
  unfold Wins at e
  rw [sum_eq_zero (fun y m => if_neg (fun a => e ⟨y,m,a⟩))]
  exact flag_nn _

omit [DecidableEq ι] in
theorem geometric {ε : ℝ} (lo : 0 ≤ 1-δ) (large : δ*(1-ε) ≤ ∑ i ∈ C, p i) (n : ℕ) :
    (1-(1-δ)^n)*(1-δ)*(1-ε) ≤ ∑ x ∈ slots n C, p x.2 * (1-δ)^(x.1+1) := by
  rw [slots, sum_product]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    simp only [← sum_mul] at ih ⊢
    refine le_trans ?_ (add_le_add ih (mul_le_mul_of_nonneg_right large (pow_nonneg lo (n+1))))
    rw [pow_succ]
    ring_nf
    exact le_rfl

/-- The finite procedure loses at most ε to each of the missing mass,
ties and the truncation of the geometric series. -/
theorem keep {ε : ℝ} (v : Valid A p) (s : B ⊆ A) (c : C ⊆ B)
    (lo : 0 ≤ 1-δ) (small : ∑ i ∈ B, p i ≤ δ)
    (large : δ*(1-ε) ≤ ∑ i ∈ C, p i) (long : (1-δ)^n ≤ ε)
    (cap : δ ≤ ε) (e : ε ≤ 1)
    (E : Finset (ℕ × ι) → Prop)
    (good : ∀ S x, x ∈ slots n C → Wins S B x → E S) :
    1-3*ε ≤ prob (slots n A) (rate p) E := by
  refine le_trans ?_ ((geometric lo large n).trans (wins_sum v s c lo small E good))
  have u := sub_nonneg.mpr e
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul (sub_le_sub_left long 1) (sub_le_sub_left cap 1) u (u.trans (sub_le_sub_left long 1))) u)
  nlinarith only [mul_nonneg (sq_nonneg ε) u, sq_nonneg ε]

theorem parameters {ζ : ℝ} (pos : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 3*ε ≤ ζ := by
  refine ⟨min (ζ/3) 1,lt_min (by positivity) (by norm_num),min_le_right _ _,?_⟩
  linarith only [min_le_left (ζ/3) 1]

end
end AHC.Local
