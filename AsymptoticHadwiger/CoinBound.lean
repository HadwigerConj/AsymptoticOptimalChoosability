import AsymptoticHadwiger.Coins
namespace AHC.Coin
open Finset Real
noncomputable section
variable {α : Type} [DecidableEq α] {A : Finset α} {p c : α → ℝ} {i : α}
  {f g : Finset α → ℝ} {u : ℝ}


theorem quadratic {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1 + x + x^2 := by
  linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le h)).2]

theorem two_point {t x b : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (d : |x| ≤ b) (small : b ≤ 1) :
    (1-t)*exp (-t*x) + t*exp ((1-t)*x) ≤ exp (t*b^2) := by
  have a : 0 ≤ 1-t := sub_nonneg.mpr hi
  have e : |(-t)*x| ≤ 1 := by
    rw [abs_mul,abs_neg,abs_of_nonneg lo]
    exact (mul_le_of_le_one_left (abs_nonneg x) hi).trans (d.trans small)
  have k : |(1-t)*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg a]
    exact (mul_le_of_le_one_left (abs_nonneg x) (by linarith)).trans (d.trans small)
  have x2 : x^2 ≤ b^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) d 2
  linarith only [mul_le_mul_of_nonneg_left (quadratic e) a,
    mul_le_mul_of_nonneg_left (quadratic k) lo,mul_le_mul_of_nonneg_left x2 lo,
    sq_nonneg (t*x),add_one_le_exp (t*b^2)]

theorem mix {t x y z b : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (d : |y-x| ≤ b) (small : b ≤ 1) :
    (1-t)*exp (x+z) + t*exp (y+z) ≤ exp ((1-t)*x + t*y + (t*b^2+z)) := by
  let m := (1-t)*x+t*y
  have h := mul_le_mul_of_nonneg_right (two_point lo hi d small) (exp_pos (m+z)).le
  rw [add_mul,mul_assoc,mul_assoc,← exp_add,← exp_add,← exp_add,
    show -t*(y-x)+(m+z) = x+z by unfold m; ring,
    show (1-t)*(y-x)+(m+z) = y+z by unfold m; ring,
    show t*b^2+(m+z) = m+(t*b^2+z) by ring] at h
  exact h

def Changes (A : Finset α) (c : α → ℝ) (f : Finset α → ℝ) :=
  ∀ i ∈ A, ∀ S ⊆ A, |f (insert i S) - f S| ≤ c i

theorem mgf (h : Valid A p) (d : Changes A c f) (nu : 0 ≤ u)
    (small : ∀ i ∈ A, u*c i ≤ 1) :
    avg A p (fun S => exp (u * f S)) ≤
      exp (u * avg A p f + ∑ i ∈ A, p i * (u*c i)^2) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i A n ih =>
    have m := mem_insert_self i A
    have sub := subset_insert i A
    have v := h.sub sub
    have s := fun j (a : j ∈ A) => small j (sub a)
    let g (S : Finset α) := f (insert i S)
    have left := ih (f := f) v (fun j hj S u => d j (sub hj) S (u.trans sub)) s
    have right := ih (f := g) v (by
      intro j hj S a
      unfold g
      rw [insert_comm i j]
      exact d j (sub hj) _ (insert_subset m (a.trans sub))) s
    have b : |u * avg A p g - u * avg A p f| ≤ u*c i := by
      rw [← mul_sub,abs_mul,abs_of_nonneg nu]
      exact mul_le_mul_of_nonneg_left (v.diff (fun S a => d i m S (a.trans sub))) nu
    rw [avg_insert n,avg_insert n,sum_insert n,mul_add,mul_left_comm u (1-p i),mul_left_comm u (p i)]
    have l := h i m
    exact (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr l.2))
      (mul_le_mul_of_nonneg_left right l.1)).trans (mix l.1 l.2 b (small i m))
end
end AHC.Coin
