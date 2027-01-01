import AsymptoticHadwiger.ErrorPatterns

/-! Calibration of every numerical hypothesis of the weighted proof. -/
namespace AHC.Quantitative
open Real State State.Sample Filter
noncomputable section
variable {x ε : ℝ} {t : ℕ}

theorem threshold_one (hx : 1200 ≤ x) (h : tower 3 (x^1000) ≤ (t:ℝ)) : 1 < (t:ℝ) := by
  have p : 1 < x := by linarith
  exact (one_lt_pow₀ p (by decide : (1000:ℕ) ≠ 0)).trans_le ((bottom _ _).trans h)

theorem absorb (hx : 1200 ≤ x) (h : tower 3 (x^1000) ≤ (t:ℝ)) {a g : ℝ}
    (a' : a ≤ exp (x^50)) (g' : (1/x)^2/1000 ≤ g) : a ≤ (t:ℝ)^g := by
  have p : 0 < (t:ℝ) := zero_lt_one.trans (threshold_one hx h)
  have b := (power_error hx h a' g').trans (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))
  rw [rpow_neg p.le,← div_eq_mul_inv,div_le_iff₀ (rpow_pos_of_pos p _),one_mul] at b
  exact b

theorem calibration_room (hx : 1200 ≤ x) (h : tower 3 (x^1000) ≤ (t:ℝ))
    (hd : 0 < 1/x) (ht : 1 < (t:ℝ)) :
    Room (paperParams (1/x) hd t ht) := by
  let η := (1/x)^2/25
  have tp := zero_lt_one.trans ht
  have lo : 1 ≤ x := by linarith
  have sm : (1/x)^2 ≤ (1/1200:ℝ)^2 :=
    pow_le_pow_left₀ hd.le (one_div_le_one_div_of_le (by norm_num) hx) _
  have ten : 10 ≤ exp (x^50) := by
    linarith only [hx,le_self_pow₀ lo (by decide : (50:ℕ) ≠ 0),add_one_le_exp (x^50)]
  have h1 : 10 ≤ (t:ℝ)^(0.005:ℝ) := absorb hx h ten (by linarith only [sm])
  have h2 : 10 ≤ (t:ℝ)^(0.00001-η) := absorb hx h ten (by unfold η; linarith only [sm])
  have h3 : 10 ≤ (t:ℝ)^(5*η) := absorb hx h ten (by unfold η; linarith [sq_nonneg (1/x)])
  refine ⟨?_,?_,?_⟩
  · change (t:ℝ)^(-0.005:ℝ) ≤ 1/10
    rw [rpow_neg tp.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  · change (t:ℝ)^(-0.00001:ℝ) ≤ (t:ℝ)^(-η)/10
    have l := mul_le_mul_of_nonneg_left h2 (rpow_nonneg tp.le (-0.00001))
    rw [← rpow_add tp, show (-0.00001:ℝ) + (0.00001 - η) = -η by ring] at l
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 10)).mpr l
  · change 1 / (⌈(t:ℝ)^(6*η)⌉₊ : ℝ) ≤ (t:ℝ)^(-η)/10
    apply (one_div_le_one_div_of_le (rpow_pos_of_pos tp _) (Nat.le_ceil _)).trans
    rw [one_div,← rpow_neg tp.le,le_div_iff₀ (by norm_num : (0:ℝ) < 10)]
    have l := mul_le_mul_of_nonneg_left h3 (rpow_nonneg tp.le (-(6*η)))
    rw [← rpow_add tp,show -(6*η) + 5*η = -η by ring] at l
    exact l

theorem rates_at (hx : 1200 ≤ x) (h : tower 3 (x^1000) ≤ (t:ℝ))
    (matchLaw : Matching.Rounds t) (lo : (1/x)^10/2 ≤ ε) :
    WeightRates (1/x) ε (pure t) := by
  have p : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have hd : 0 < 1/x := by positivity
  have a : 1/x ≤ 1/1200 := one_div_le_one_div_of_le (by norm_num) hx
  have sm := pow_le_pow_left₀ hd.le a 2
  have ep : 0 < ε := lt_of_lt_of_le (by positivity) lo
  have nb : 1/ε ≤ 2*x^10 := by
    refine (one_div_le_one_div_of_le (by positivity) lo).trans ?_
    rw [one_div_pow]
    field_simp
    norm_num
  have all : 200*x^10 ≤ exp (x^50) := by
    calc
      _ ≤ x*x^10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x^11 := by ring
      _ ≤ x^50 := pow_le_pow_right₀ p (by decide)
      _ ≤ _ := by linarith only [add_one_le_exp (x^50)]
  have cost : 100/ε ≤ exp (x^50) := by
    rw [show (100:ℝ)/ε = 100*(1/ε) by ring]
    linarith only [nb,all]
  have path := path_size hx
  have first := lists_size hx (c:=7) (by norm_num) (by norm_num)
  have second := lists_size hx (c:=19) (by norm_num) le_rfl
  have ends := ends_size hx
  have le : x ≤ x^2 := by nlinarith
  have high : x ≤ x^10 := le_self_pow₀ p (by decide)
  have fixed : 3000 ≤ exp (x^50) := by linarith only [hx,high,all]
  have sum : 16/(1/x) ≤ exp (x^50) := by
    rw [div_div_eq_mul_div,div_one]
    linarith only [high,hx,all]
  constructor
  · exact eventually_pure.mpr (by exact_mod_cast threshold_one hx h)
  · exact @matchLaw
  · exact fun d _ => eventually_pure.mpr (calibration_room hx h d)
  all_goals apply eventually_pure.mpr
  all_goals apply absorb hx h
  all_goals first
    | exact shape_count hx
    | (apply binary hx; push_cast; linarith only [path,first,ends,le,hx])
    | (apply patterns hx; linarith only [first,second,sq_nonneg x])
    | (apply max_le <;> linarith only [cost,fixed])
    | (refine le_trans (div_le_div_of_nonneg_right ?_ ep.le) cost; norm_num)
    | linarith only [sm,sq_nonneg (1/x),fixed,cost,sum,one_div_pos.mpr ep]

end
end AHC.Quantitative
