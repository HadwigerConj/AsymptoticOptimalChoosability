import AsymptoticHadwiger.LabelTable

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

open Real
variable {t : ℕ}

theorem prescription_count (ht : 1 < (t:ℝ))
    (count : (D.card:ℝ) ≤ ⌈(t:ℝ)^(δ^2/25)⌉₊)
    (classes : (C.card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)))
    (many : (3:ℝ)^k * 2 ≤ scale t)
    (exp : (δ^2/25) * (k:ℝ) + 8*(δ^2/25) ≤ (n:ℝ)*0.001) :
    ((D.card:ℝ)+1)^k * (C.card * 2) ≤ scale t^(n+1) := by
  have tp := zero_lt_one.trans ht
  let η := δ^2/25
  have d : (D.card:ℝ)+1 ≤ 3*(t:ℝ)^η := by
    have one : 1 ≤ (t:ℝ)^η := one_le_rpow ht.le (by unfold η; positivity)
    have c := Nat.ceil_lt_add_one (rpow_nonneg tp.le η)
    change (D.card:ℝ) ≤ ⌈(t:ℝ)^η⌉₊ at count
    linarith only [count,one,c]
  have kpos := rpow_nonneg tp.le η
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ (D.card:ℝ)+1) d k
  calc
    _ ≤ (3*(t:ℝ)^η)^k * ((t:ℝ)^(8*η)*2) :=
      mul_le_mul b (mul_le_mul_of_nonneg_right classes (by norm_num)) (by positivity)
        (by positivity)
    _ = ((t:ℝ)^(η * k + 8*η)) * (3^k*2) := by
      rw [mul_pow,rpow_add tp,rpow_mul_natCast tp.le]
      ring
    _ ≤ scale t^n * scale t := by
      apply mul_le_mul _ many (by positivity) (by unfold scale; positivity)
      rw [scale_pow ht]
      exact rpow_le_rpow_of_exponent_le ht.le (by unfold η; linarith only [exp])
    _ = _ := (pow_succ _ _).symm

theorem first_prescription_power (hd : 0 < δ) (hs : δ ≤ 1/100) :
    δ^2/25 * (⌈7/δ^2⌉₊:ℝ) + 8*(δ^2/25) ≤ (281:ℝ)*0.001 := by
  have d := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ 7/δ^2))
    (by positivity : 0 < δ^2)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : δ^2 ≠ 0)] at d
  nlinarith

theorem second_prescription_power (hd : 0 < δ) (hs : δ ≤ 1/100) :
    δ^2/25 * (⌈19/δ^2⌉₊:ℝ) + 8*(δ^2/25) ≤ (761:ℝ)*0.001 := by
  have d := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ 19/δ^2))
    (by positivity : 0 < δ^2)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : δ^2 ≠ 0)] at d
  nlinarith

end
end AHC.State.Sample
