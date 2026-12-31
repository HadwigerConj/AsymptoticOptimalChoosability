import AsymptoticHadwiger.ReachedCount
import AsymptoticHadwiger.MissEnd
import AsymptoticHadwiger.SeparatorProof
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

variable {pieces : Finset Names} {loss : Names}


open Filter

/-- Lemma 14, with the chosen free end numbered last. The partition,
representatives, preselection and two row tests are from Sections 4 and 6.
The private miss and its avoidance of reached pieces are from Lemma 13. -/
theorem few_pieces {ε : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    let a := (t:ℝ)^(0.945:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) → (1+ε/2)*t < value p d →
    ∀ {L : ℕ → ℕ → Prop} {C P B Y loss : Names} {J' : Set ℕ} {k : ℕ}
      {f : ℕ → ℕ} {n i : ℕ} {pieces D : Finset Names},
    LightSetup p d y δ L C P J' k f n →
    OutsidePieces d C (parity f n 1) loss pieces →
    f (n-1) ∉ loss → (loss.card:ℝ) ≤ (t:ℝ)^(0.995:ℝ) →
    PairTests p d Y D ((t:ℝ)^(0.3:ℝ)+1) → D.card ≤ 2 →
    (∀ S ∈ D, S.card ≤ P.card+1) →
    (∀ x ∈ C, x ∉ loss → EndCandidate d p.q y L P (f n) (f (n-1)) x → x ∈ Y) →
    Preselection d p.q y L B P (f n) pieces ⌈7/δ^2⌉₊ →
    i ∈ misses d P → PrivateAt L P (f n) i →
    (∀ W ∈ pieces, a ≤ (hood d.G W (f n)).card → ∀ x ∈ W, ¬L i x) →
    pieces.card ≤ ⌈1/p.β⌉₊ →
    (∀ W ∈ pieces, Region d W a) →
    (∀ W ∈ pieces, ∀ j ∈ d.A, (contact L W j).Nonempty → a ≤ (contact L W j).card) →
    (∀ W ∈ pieces, ∀ x ∈ W,
      a ≤ ((W.filter fun u => rounded p d u = rounded p d x).card:ℝ)) →
    (reached d.G L P (f n) pieces a).card < ⌈7/δ^2⌉₊ := by
  let c := (1+(1+δ))/((1+δ)-1)
  filter_upwards [scale_large 3000,scale_large (2^(⌈c⌉₊+2)),eventual_room δ hd hs,
    Boundary.separator δ hd hs he] with t big many room sep
  intro ht p y a F U d v small high L C P B Y loss J' k f n i pieces D l part keep total
    pairs count rows retain pre m priv miss number reg freq thick
  obtain ⟨nr,rho,rank,un,ln,sz⟩ := scale_budget hd hs ht big small
  have space : SamplingSpace p U (scale t) := ⟨big,nr,rho,rank,un⟩
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have ea : a = scale t^945 := by unfold a; rw [scale_pow ht]; norm_num
  have eb : (t:ℝ)^(0.3:ℝ) = scale t^300 := by rw [scale_pow ht]; norm_num
  have et : (t:ℝ)^(0.995:ℝ) = scale t^995 := by rw [scale_pow ht]; norm_num
  have len : P.card ≤ ⌈c⌉₊ := Nat.cast_le.mp (l.first.small.le.trans (Nat.le_ceil c))
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_right len 2)).trans many
  rw [ey] at l pre retain
  rw [ea] at miss reg freq thick ⊢
  rw [eb] at pairs
  rw [et] at total
  have pt : 0 < p.θ := rpow_pos_of_pos (by linarith : 0 < (t:ℝ)) _
  exact l.reached_count space v (room ht) (test_bounds hd ht big sz)
    (sep ht F U d small v high).1 pt part keep few
    (piece_costs hd ht space v l.first.sample few total count rows (f n))
    pairs retain pre m priv miss ((Nat.cast_le.mpr number).trans ln) reg freq thick
end
end AHC.State.Sample
