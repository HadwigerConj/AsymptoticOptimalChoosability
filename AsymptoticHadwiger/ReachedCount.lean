import AsymptoticHadwiger.PieceCosts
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


theorem LightSetup.reached_count (l : LightSetup p d (z^120) δ L C P J' k f n)
    (space : SamplingSpace p U z) (vld : Extremal p F U d) (room : Room p)
    (test : TestBounds p (z^120) z) (cut : Boundary.NoCut p U d) (pt : 0 < p.θ)
    (part : OutsidePieces d C (parity f n 1) loss pieces)
    (keep : f (n-1) ∉ loss) (few : (2:ℝ)^(P.card+2) ≤ z)
    (fees : CutCosts p (z^120) b cost (omissions d p.q (z^120) P loss (f n)) D)
    (pairs : PairTests p d Y D b)
    (retain : ∀ x ∈ C, x ∉ loss → EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x → x ∈ Y)
    (pre : Preselection d p.q (z^120) L B P (f n) pieces ⌈7/δ^2⌉₊)
    (m : i ∈ misses d P) (priv : PrivateAt L P (f n) i)
    (miss : ∀ W ∈ pieces, z^945 ≤ (hood d.G W (f n)).card → ∀ x ∈ W, ¬L i x)
    (size : (pieces.card:ℝ) ≤ z^2)
    (reg : ∀ W ∈ pieces, Region d W (z^945))
    (freq : ∀ W ∈ pieces, ∀ i ∈ d.A, (contact L W i).Nonempty → z^945 ≤ (contact L W i).card)
    (thick : ∀ W ∈ pieces, ∀ x ∈ W,
      z^945 ≤ ((W.filter fun u => rounded p d u = rounded p d x).card:ℝ)) :
    (reached d.G L P (f n) pieces (z^945)).card < ⌈7/δ^2⌉₊ := by
  have sub : reached d.G L P (f n) pieces (z^945) ⊆ pieces := filter_subset _ _
  exact l.count space vld room test pre m priv sub
    ((Nat.cast_le.mpr (card_le_card sub)).trans size)
    (fun W h => part.sub W (sub h))
    (fun W h => miss W (sub h) (mem_filter.mp h).2.1)
    (fun W h T u => part.apart W (sub h) T (sub u))
    (fun W h => reg W (sub h)) (fun _ h => (mem_filter.mp h).2.1)
    (fun W h => thick W (sub h))
    (fun W h => l.reached_heavy space vld room test cut pt part keep few fees pairs retain h
       (reg W (sub h)) (freq W (sub h)))

variable {t : ℕ}

theorem piece_costs (hd : 0 < δ) (ht : 1 < (t:ℝ))
    (space : SamplingSpace (paperParams δ hd t ht) U (scale t))
    (vld : Extremal (paperParams δ hd t ht) F U d)
    (sample : Sampled d (paperParams δ hd t ht).q (scale t^120) P)
    (few : (2:ℝ)^(P.card+2) ≤ scale t)
    (total : (loss.card:ℝ) ≤ scale t^995) (count : D.card ≤ 2)
    (small : ∀ S ∈ D, S.card ≤ P.card+1) (v : ℕ) :
    let p := paperParams δ hd t ht
    CutCosts p (scale t^120) (scale t^300+1) (scale t^50)
      (omissions d p.q (scale t^120) P loss v) D := by
  intro p
  have tp : 0 < (t:ℝ) := by linarith
  have q : p.q = (scale t^30)⁻¹ := by
    change (t:ℝ)^(-(0.03:ℝ)) = _
    rw [rpow_neg tp.le,scale_pow ht]
    norm_num
  have th : p.θ = (scale t^5)⁻¹ := by
    change (t:ℝ)^(-(0.005:ℝ)) = _
    rw [rpow_neg tp.le,scale_pow ht]
    norm_num
  have z : 0 < scale t := by linarith only [space.large]
  refine ⟨by positivity,space.price q th count ?_,?_,?_⟩
  · intro S h
    have b : (↑(P.card+2):ℝ) < (2:ℝ)^(P.card+2) := by
      exact_mod_cast Nat.lt_two_pow_self (n:=P.card+2)
    exact (Nat.cast_le.mpr ((small S h).trans (Nat.le_succ _))).trans (b.le.trans few)
  · rw [scale_pow ht]
    exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)
  refine (space.budget th (space.omitted vld sample few total v)).trans ?_
  rw [scale_pow ht]
  exact rpow_le_rpow_of_exponent_le ht.le (by norm_num)
end
end AHC.State.Sample
