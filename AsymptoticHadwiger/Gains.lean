import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AHC

/-- Lemma 17 (lem:gains). All six conclusions with the constants of the paper. -/
theorem gains (δ A c M P s Y f : ℝ) (hd : 0 < δ) :
    let r := 1+δ
    let L := 1+r
    let k := 1/r
    let γ := r-k
    let σ := r^2/L
    let H := r*(s+Y)-f
    let ω := k*(1+s)-M-f
    let l := A+c-r-H
    let l₂ := 1+c-r*(A+P)
    let G := r*(A+1)+H-c-P
    let G' := r*f-s-l₂
    let g := max G G'
    0 ≤ c → c ≤ M → 0 ≤ s → r*M < A →
    0 < ω → M+ω+γ*(1+s) < Y →
    L*(M+ω)+r*γ-k < H → 0 < l₂ →
    H+2*l < G ∧ L*A+γ-(1+k)*c < G-H ∧
    r*A-(1-σ)*M+σ*ω+r*γ < g ∧
    A+l < 2*g ∧ A+r*ω < 2*r*g ∧ L*A < L*g+r^2*M := by
  intro r L k γ σ H ω l l₂ G G' g hc cm hs ra hw hy hh hp
  have hr : 1 < r := by unfold r; linarith
  have rp : 0 < r := by linarith
  have lp : 0 < L := by unfold L; linarith
  have kp : 0 < k := by unfold k; positivity
  have kl : k < 1 := (div_lt_one rp).mpr hr
  have rk : r*k = 1 := by unfold k; field_simp
  have gp : 0 < γ := by unfold γ; linarith
  have mp := hc.trans cm
  have ap : 0 < A := lt_of_le_of_lt (mul_nonneg rp.le mp) ra
  have lower : 1/2 < σ := by
    apply (lt_div_iff₀ lp).mpr
    unfold L; nlinarith
  have sl : L*σ = r^2 := by unfold σ; field_simp
  have second : L*A+γ-(1+k)*c < G-H := by
    have e := mul_pos kp hp
    unfold l₂ at e
    unfold G L γ
    linarith only [e, congrArg (fun x : ℝ => x*A) rk, congrArg (fun x : ℝ => x*P) rk]
  have hlow : 2*M+r*γ-k < H := by
    have ml : 2*M ≤ L*M := by unfold L; nlinarith
    linarith only [hh,ml,mul_pos lp hw]
  have first : H+2*l < G := by
    unfold l
    have la : 2*A ≤ L*A := by unfold L; nlinarith
    have kc : k*c ≤ M := by nlinarith
    linarith only [second, hlow, gp, la, kc, cm, hr, kl, mul_pos rp gp]
  -- Multiply the first gain by r to eliminate P without division.
  have cancel : r*G + G' = L*r*A + r*γ + r^2*Y + r*γ*s - L*c := by
    unfold G G' l₂ H L γ
    linarith only [rk, congrArg (fun x : ℝ => x*s) rk]
  have avg : L*g ≥ r*G + G' := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_left (show G ≤ g from le_max_left _ _) rp.le,
      (show G' ≤ g from le_max_right _ _)]
  have middle : r*A-(1-σ)*M+σ*ω+r*γ < g := by
    apply lt_of_mul_lt_mul_left _ lp.le
    have ident : L*(r*A-(1-σ)*M+σ*ω+r*γ) =
        L*r*A - L*M + r^2*(M+ω) + r*γ + r^2*γ := by
      rw [show L*(r*A-(1-σ)*M+σ*ω+r*γ) =
        L*r*A-L*M+L*σ*(M+ω)+L*r*γ by ring, sl]
      unfold L; ring
    rw [ident]
    have hys : M+ω+γ < Y := by nlinarith only [hy,mul_nonneg gp.le hs]
    linarith only [avg,cancel,mul_lt_mul_of_pos_left hys (sq_pos_of_pos rp),
      mul_le_mul_of_nonneg_left cm lp.le, mul_nonneg (mul_pos rp gp).le hs]
  have hm : A+l < 2*A-M := by
    unfold l
    linarith only [hlow, cm, hr, kl, mul_pos rp gp]
  have mid : A - M/2 + ω/2 < g := by
    linarith only [middle, mul_le_mul_of_nonneg_right hr.le ap.le,
      mul_le_mul_of_nonneg_right lower.le mp, mul_lt_mul_of_pos_right lower hw,
      mul_pos rp gp]
  have last : L*A < L*g+r^2*M := by
    have t : L/2 < r^2 := by unfold L; nlinarith
    linarith only [mul_lt_mul_of_pos_left mid lp, mul_le_mul_of_nonneg_right t.le mp,
      mul_pos lp hw]
  exact ⟨first,second,middle,by linarith only [mid,hm,hw],
    by linarith only [mul_lt_mul_of_pos_left mid rp,ra,mul_lt_mul_of_pos_right hr ap],last⟩

end AHC
