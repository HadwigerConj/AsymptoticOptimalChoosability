import AsymptoticHadwiger.CutRates

namespace AHC.Matching
open State
noncomputable section

/-- Version sufficient for the separator, allowing mixed edge sizes and
degrees below one. -/
def Rounds (t : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] {V : Names} {F : Finset α} {e : α → Names} {a : α → ℝ},
    V.card ≤ t^2 →
    Fractional V F e a ⌊(t:ℝ)^(0.00001:ℝ)⌋₊ ((t:ℝ)^(-0.01:ℝ)) →
    ∃ ν, Law F e a ((t:ℝ)^(-0.00007:ℝ)) ν
end
end AHC.Matching

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}

open Real Filter
variable {δ ε : ℝ} {hd : 0 < δ} {t : ℕ} {ht : 1 < (t:ℝ)}

open Matching

theorem order_rate (hd : 0 < δ) (hs : δ ≤ 0.01) (ht : 1 < (t:ℝ))
    (n : (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100)) (big : 2 ≤ (t:ℝ)^(0.5:ℝ)) :
    U.card ≤ t^2 := by
  have pos : 0 < (t:ℝ) := by linarith
  have b := n.trans (mul_le_mul_of_nonneg_right big (by positivity))
  rw [← rpow_add pos] at b
  have z := b.trans (rpow_le_rpow_of_exponent_le ht.le
    (show (0.5:ℝ)+(1+δ^2/100) ≤ 2 by nlinarith))
  rw [rpow_two] at z
  exact_mod_cast z

theorem Cut.theta_size (g : b.Cut d Y Z) (h : Extremal (paperParams δ hd t ht) F U d)
    (hs : δ ≤ 0.01) (n : (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100)) :
    (paperParams δ hd t ht).θ * b.H.card ≤ 2*(t:ℝ)^(0.99998:ℝ) := by
  have pos : 0 < (t:ℝ) := by linarith
  have u : (b.H.card:ℝ) ≤ U.card :=
    Nat.cast_le.mpr (card_le_card (g.inside.trans (subset_union_left.trans h.live_sub)))
  change (t:ℝ)^(-0.005:ℝ)*_ ≤ _
  apply (mul_le_mul_of_nonneg_left (u.trans n) (by positivity)).trans
  rw [mul_left_comm,← rpow_add pos]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht.le (by nlinarith)) (by norm_num)

def NoCut (p : Params) (U : Names) (d : Data) : Prop :=
  ∀ (b : Boundary) (Y Z : Names) (B : Images), b.Cut d Y Z →
    (Z.card:ℝ) ≤ (p.t:ℝ)^(0.99998:ℝ) → Admissible p U B →
    cost p.q B ≤ (p.t:ℝ)^(0.9:ℝ) → isolates p d b B → False

theorem separator_of_rounding (δ : ℝ) (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ), Rounds t →
    let p := paperParams δ hd t ht
    ∀ (F : SimpleGraph ℕ) (U : Names) (d : Data),
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → Extremal p F U d →
      (1+ε/2)*t < value p d → NoCut p U d := by
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventual_min_degree δ hd he,interior_rates hd hs he,big_margin δ hd hs he,
    lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.5)).eventually_ge_atTop 2)]
    with t deg rates room large
  intro ht round p F U d n h high b Y Z B g z adm cheap iso
  have pos : 0 < (t:ℝ) := by linarith
  let m := ε*t/5
  let K := value p d - p.β*m/2
  let D := (t:ℝ)^(0.99998:ℝ)
  have dp : 0 < D := by unfold D; positivity
  have mp : 0 < m := by unfold m; positivity
  have theta : 0 < p.θ := rpow_pos_of_pos pos _
  obtain ⟨strong,small,rank,tiny⟩ := room ht
  obtain ⟨tau,costB⟩ := rates ht
  have marks (x) (l : x ∈ d.live) : ((incident d x).card:ℝ) ≤ D :=
    (h.marks_bound l).trans (rpow_le_rpow_of_exponent_le ht.le (by norm_num))
  have loss (x) (l : x ∈ d.live) : lossBound p p.β (project {x} d.E) ≤ 4*D :=
    (h.vertex_loss l).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le ht.le (by norm_num)) (by norm_num))
  change (Z.card:ℝ) ≤ D at z
  change 100*D ≤ ε*t at small
  obtain ⟨inH,inY⟩ := g.sides h theta high (deg ht F U d h high) loss marks z
    (by change 20*D ≤ ε*t; linarith only [dp,small])
  change m ≤ b.H.card at inH
  change m ≤ Y.card at inY
  have kp : 0 ≤ K := by
    have one : p.β ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht.le (by nlinarith)
    have u := mul_le_of_le_one_left mp.le one
    unfold K
    unfold m at u mp ⊢
    linarith only [u,mp,high,pos]
  have drop : m + b.H.card ≤ (d.O.card:ℝ) := by linarith only [g.drop,inY]
  obtain ⟨μ,cover,spread⟩ := g.toPaired.cover (a := m) h hs n tau costB le_rfl mp.le kp drop
  have w : Interior p d b K ((t:ℝ)^(-0.029:ℝ)) μ := ⟨cover,spread⟩
  have law := round (order_rate hd hs ht n large)
    (w.fractional g.toPaired h rank (by positivity) tiny)
  obtain ⟨P,sub,row,W,choose,acc⟩ := w.witnesses g.toPaired h (by positivity) law
  obtain ⟨block,proj,err⟩ := row_errors h hs row
  have thetaB : p.θ*b.H.card ≤ 2*D := g.theta_size h hs n
  change cost p.q (project P d.E) ≤ 2*D at proj
  change (p.R:ℝ)*cost p.q (project P d.E)/p.θ ≤ 2*D at err
  change 100*D ≤ p.β*(ε*t) at strong
  change ((blocked d P).card:ℝ) ≤ D at block
  apply g.contradiction h theta iso adm inH (K := K) rfl sub row choose acc
  · have cb : cost p.q B ≤ D := cheap.trans (rpow_le_rpow_of_exponent_le ht.le
      (by norm_num : (0.9:ℝ) ≤ 0.99998))
    unfold m
    linarith only [thetaB,cb,proj,small,dp]
  · have l : (t:ℝ)^(-0.00007:ℝ) * (p.t:ℝ) ≤ D := by
      have u := rpow_le_rpow_of_exponent_le ht.le
        (show (-0.00007:ℝ)+1 ≤ 0.99998 by norm_num)
      rwa [rpow_add pos _ 1,rpow_one] at u
    unfold m
    linarith only [strong,z,l,block,err,dp]
end Boundary

end
end AHC.State
