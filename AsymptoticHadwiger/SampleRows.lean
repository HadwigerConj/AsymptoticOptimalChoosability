import AsymptoticHadwiger.SampleBudget
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}


theorem Sampled.low (h : Sampled d q y S) (nq : 0 ≤ q) (py : 1 ≤ y)
    (ind : d.G.IsIndepSet ↑S) (s : J ⊆ S) (big : 2 ≤ J.card) :
    y^(J.card-1) * degree q d.E J ≤ 1 := by
  have u := h.light J s
  have k : d.G.IsIndepSet ↑J := fun _ i _ j => ind (s i) (s j)
  rw [term,if_pos ⟨big,k⟩] at u
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ py (Nat.sub_le _ _))
    (degree_nn nq _ _)).trans u.le

structure TestBounds (p : Params) (y z : ℝ) : Prop where
  pq : 0 < p.q
  py : 1 ≤ y
  size : z^2 * (1/(p.q*y)) ≤ 1
  cost : (z^2)^2 * (1/(p.q*y)) ≤ p.θ
  limit : 1/p.β + 2 ≤ z^2

theorem TestBounds.row (h : TestBounds p y z) (s : Sampled d p.q y S)
    (ind : d.G.IsIndepSet ↑S) (small : (S.card:ℝ) ≤ z^2) (v : Valid p F U d) :
    Row p d S := by
  refine ⟨s.sub.trans subset_union_left,?_,?_,?_,?_⟩
  · exact fun _ i _ _ j _ e => ind i j e.ne e
  · exact fun _ i l => False.elim (v.off (s.sub i) l)
  · exact fun e m i => False.elim (v.off (s.sub i) (v.marks e m).1)
  have py : 0 < y := zero_lt_one.trans_le h.py
  have nq := h.pq
  have b : 0 ≤ 1/(p.q*y) := by positivity
  exact pass_of_small h.pq py ((mul_le_mul_of_nonneg_right small b).trans h.size)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) small 2) b).trans h.cost)
    (fun _ => s.low p.hq h.py ind)

theorem TestBounds.card (h : TestBounds p y z) (v : Extremal p F U d)
    (s : Sampled d p.q y S) (ind : d.G.IsIndepSet ↑S) :
    (S.card:ℝ) ≤ 1/p.β := by
  by_contra! b
  have lt : ⌊1/p.β⌋₊ < S.card := Nat.floor_lt (by exact div_nonneg zero_le_one p.hb.le) |>.mpr b
  obtain ⟨J,m,c⟩ := exists_subset_card_eq (show ⌊1/p.β⌋₊+1 ≤ S.card by omega)
  have q : (J.card:ℝ) ≤ z^2 := by
    rw [c,Nat.cast_add,Nat.cast_one]
    linarith only [h.limit,Nat.floor_le (div_nonneg zero_le_one p.hb.le)]
  have a := h.row (s.mono m) (fun _ u _ w => ind (m u) (m w)) q v.toValid
  have t := (le_div_iff₀ p.hb).mpr (v.row_size a)
  rw [c,Nat.cast_add,Nat.cast_one] at t
  exact (Nat.lt_floor_add_one _).not_ge t

theorem test_bounds {δ : ℝ} {t : ℕ} (hd : 0 < δ) (ht : 1 < (t:ℝ))
    (big : 3000 ≤ scale t) (sz : 1/(paperParams δ hd t ht).β ≤ scale t) :
    TestBounds (paperParams δ hd t ht) (scale t^120) (scale t) := by
  have tp : 0 < (t:ℝ) := by linarith
  have g : 1 ≤ scale t := by linarith
  have eq : 1/((paperParams δ hd t ht).q * scale t^120) = 1/scale t^90 := by
    change 1/((t:ℝ)^(-0.03:ℝ) * scale t^120) = _
    rw [scale_pow ht,scale_pow ht,← rpow_add tp]
    norm_num
  have t5 : (paperParams δ hd t ht).θ = 1/scale t^5 := by
    change (t:ℝ)^(-0.005:ℝ) = _
    rw [rpow_neg tp.le,scale_pow ht,one_div]
    norm_num
  refine ⟨rpow_pos_of_pos tp _,one_le_pow₀ g,?_,?_,?_⟩
  · rw [eq,mul_one_div]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ g (by decide)) (by positivity)
  · rw [eq,t5,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_mul,← pow_add]
    exact pow_le_pow_right₀ g (by decide)
  linarith only [big,sz,power_gap big (by decide : 1 < 2) (by norm_num : (2:ℝ) ≤ 3000)]
end
end AHC.State.Sample
