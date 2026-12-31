import AsymptoticHadwiger.DesignatedPair
import AsymptoticHadwiger.PieceSelection
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {N K M' : Names} {o : ℝ}


theorem family_size (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (fam : Family d p.q (z^120) (z^300) W I) :
    (I.card:ℝ) + W.card/2 ≤ p.t + z^950 ∧
      ∃ B : Boundary, B.Paired d ∧ B.I = I ∧ B.paired ⊆ W ∧
        ((W \ B.paired).card:ℝ) < z^950 := by
  have big := space.large
  have one : 1 ≤ z := by linarith
  have hz : 0 < z := by linarith
  obtain ⟨B,pair,_,eq,sub,loss⟩ := fam.pair vld (by positivity) (by positivity)
    (empty_subset _) (by simp)
  have upper : z^120*(p.R*p.ρ) ≤ z^122 := by
    have := space.nonneg
    have e := space.rho
    have r := space.rank
    calc
      _ ≤ z^120*(z*z) := by gcongr
      _ = z^122 := by ring
  have u := space.nonneg
  have small : ((W \ B.paired).card:ℝ) < z^950 := by
    have l := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hz.le 120) (mul_nonneg (Nat.cast_nonneg _) u)) upper 2
    rw [← pow_mul z 122] at l
    rw [← pow_mul z 300] at loss
    linarith only [l,loss,power_gap big (by decide : 300*2 < 950) (by norm_num : (3:ℝ) ≤ 3000),
      power_gap big (by decide : 122*2 < 950) (by norm_num : (3:ℝ) ≤ 3000),pow_pos hz 950]
  refine ⟨?_,B,pair,eq,sub,small⟩
  have b := pair.labels_card vld
  rw [Boundary.labels,card_union_of_disjoint ((pair.label_disjoint vld.toValid).mono_left
    subset_union_left),eq] at b
  have c : B.paired.card ≤ B.P.card + B.P.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have t := card_sdiff_add_card_eq_card sub
  have bound : W.card + 2*I.card ≤ 2*p.t + (W \ B.paired).card := by omega
  have k : (W.card:ℝ) + 2*I.card ≤ 2*p.t + (W \ B.paired).card := by exact_mod_cast bound
  linarith only [small,k,pow_pos hz 950]

theorem test_cost (space : SamplingSpace p U z) (qt : p.q = (z^30)⁻¹) (th : p.θ = (z^5)⁻¹)
    (count : D.card ≤ 3) (small : ∀ K ∈ D, (K.card:ℝ) ≤ z) :
    (∑ K ∈ D, K.card * (p.ρ + p.θ)) ≤ p.q*z^35 := by
  have big := space.large
  have one : 1 ≤ z := by linarith
  have hz : 0 < z := by linarith
  have t : p.θ ≤ z := by
    rw [th]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ one)).trans one
  have n : 0 ≤ p.θ := by rw [th]; positivity
  have a := space.nonneg
  calc
    _ ≤ ∑ _K ∈ D, z * (z+z) := sum_le_sum fun K m =>
      mul_le_mul (small K m) (add_le_add space.rho t) (by positivity) hz.le
    _ ≤ 3 * (z * (z+z)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = 6*z^2 := by ring
    _ ≤ z^5 := power_gap big (by decide) (by norm_num)
    _ = _ := by rw [qt,show z^35 = z^30 * z^5 by rw [← pow_add],inv_mul_cancel_left₀ (by positivity)]

theorem test_isolation (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (qt : p.q = (z^30)⁻¹) (th : p.θ = (z^5)⁻¹)
    (count : D.card ≤ 3) (small : ∀ K ∈ D, (K.card:ℝ) ≤ z)
    (active : I ⊆ d.A) (rows : RowTests p d W I D) :
    ∃ R T, Admissible p U R ∧ AHC.State.cost p.q R < z^50 ∧ T ⊆ W ∧
      ((W \ T).card:ℝ) < z^50 ∧ Isolated p d T I R := by
  obtain ⟨R,adm,proj,h⟩ := projections vld rows.tests
  have big := space.large
  have hz : 0 < z := by linarith
  have pq : 0 < p.q := by rw [qt]; positivity
  have price := le_of_mul_le_mul_left (h.trans (test_cost space qt th count small)) pq
  refine ⟨R,lightRows p R W,adm,price.trans_lt (pow_lt_pow_right₀ (by linarith : 1 < z)
    (by decide)),filter_subset _ _,?_,rows.separate vld.toValid active proj⟩
  have a := (discarded adm W).trans (mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _))
  have b := a.trans (mul_le_mul_of_nonneg_right space.rank (by positivity))
  rw [th] at b
  have e := mul_le_mul_of_nonneg_right b (show 0 ≤ 2*z^5 by positivity)
  rw [mul_assoc,show (z^5)⁻¹ / 2 * (2*z^5) = 1 by field_simp,mul_one] at e
  refine e.trans_lt ?_
  rw [show z*z^35*(2*z^5) = 2*z^41 by ring]
  linarith only [power_gap big (by decide : 41 < 50) (by norm_num : (3:ℝ) ≤ 3000),
    pow_pos hz 41]
end
end AHC.State.Sample
