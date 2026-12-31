import AsymptoticHadwiger.MissPieces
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


theorem exceptions_bound (hz : 3000 ≤ z) (v : Extremal p F U d) (nr : 0 ≤ p.ρ)
    (hr : p.ρ ≤ z) (rank : (p.R:ℝ) ≤ z) (sub : P ⊆ d.O) (size : (P.card:ℝ) ≤ z) :
    z^940 + ((exceptions d p.q (z^120) P).card:ℝ) ≤ z^945 := by
  have nz : 0 < z := by linarith
  have b := exceptions_size v (by positivity : 0 ≤ z^120) sub
  have l : (P.card:ℝ) * (z^120 * (p.R * p.ρ))^2 ≤ z * (z^120 * (z*z))^2 := by gcongr
  have e : z * (z^120 * (z*z))^2 = z^245 := by ring
  rw [e] at l
  linarith only [b,l,pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 245 ≤ 940),
    power_gap hz (by decide : 940 < 945) (by norm_num : (2:ℝ) ≤ 3000)]

theorem BasePath.missed_scale (hz : 3000 ≤ z) (v : Extremal p F U d)
    (room : Room p) (hr : 2 < p.L) (test : TestBounds p (z^120) z)
    (nr : 0 ≤ p.ρ) (rho : p.ρ ≤ z) (rank : (p.R:ℝ) ≤ z)
    (small : (U.card:ℝ) ≤ z^1001)
    (b : BasePath d p.q (z^120) L P E' O' M) (few : (2:ℝ)^(P ∪ M).card ≤ z)
    (pieces : ∀ W ∈ D, Accessible d p.q (z^120) L P O' W (z^945))
    (count : (D.card:ℝ) ≤ z^2) :
    ∃ i ∈ misses d P, (∀ x ∈ M, ¬L i x) ∧ ∀ W ∈ D, ∀ x ∈ W, ¬L i x := by
  have nz : 0 < z := by linarith
  have sz : (P.card:ℝ) ≤ z := by
    have s : ((P ∪ M).card:ℝ) < 2^(P ∪ M).card := by exact_mod_cast Nat.lt_two_pow_self (n := (P ∪ M).card)
    exact (Nat.cast_le.mpr (card_le_card (show P ⊆ P ∪ M from subset_union_left))).trans
      (s.le.trans few)
  have l := exceptions_bound hz v nr rho rank ((show P ⊆ P ∪ M from subset_union_left).trans b.sampled.sub) sz
  apply b.missed_piece v room hr test pieces (g:=4*z^80)
  apply sample_many hz v nr rho rank small b.sampled few count
  · exact fun W m => (pieces W m).region.delete (by positivity) l
  · exact fun W m => targets_large (pieces W m).adj (pieces W m).many l
  intro W _
  have n : (d.A.card:ℝ) ≤ z^1001 := (Nat.cast_le.mpr (card_le_card
    (v.active.trans (subset_union_right.trans v.toValid.live_sub)))).trans small
  refine (Nat.cast_le.mpr (targets_count _ _ _ _ _)).trans ?_
  push_cast
  linarith only [n,power_large hz (by decide : 0 < 1001),
    power_gap hz (by decide : 1001 < 2000) (by norm_num : (2:ℝ) ≤ 3000)]
end
end AHC.State.Sample
