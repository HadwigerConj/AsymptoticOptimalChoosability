import AsymptoticHadwiger.PiecesFinite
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


open Filter

theorem split_scale (big : 3000 ≤ z) (v : Extremal p F U d) (nr : 0 ≤ p.ρ)
    (hr : p.ρ ≤ z) (rank : (p.R:ℝ) ≤ z) (sz : 1/p.β ≤ z)
    (test : TestBounds p (z^120) z) (sub : W ⊆ d.O) :
    ∃ S ⊆ W, ((W \ S).card:ℝ) ≤ z^990 ∧
      ∃ D : Finset Names, D.card ≤ ⌈1/p.β⌉₊ ∧ StrongParts d.G S D (z^980/2) (z^960) := by
  have nz : 0 < z := by linarith
  have oz : 1 ≤ z := by linarith
  have f := choices (m:=400) (j:=90) (y:=z^120) big v (by positivity) le_rfl nr hr rank
    (by decide) (by decide)
  have hb := p.hb
  have fl := Nat.floor_le (by positivity : 0 ≤ 1/p.β)
  have cnt : (⌊1/p.β⌋₊:ℝ)+1 ≤ z^2 := by
    linarith only [fl,sz,oz,power_gap big (by decide : 1 < 2) (by norm_num : (2:ℝ) ≤ 3000)]
  have cap : ⌊1/p.β⌋₊+1 ≤ ⌊z^90⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact cnt.trans (pow_le_pow_right₀ oz (by decide))
  have gg : z^960 < z^980/2 := by
    linarith only [power_large big (by decide : 0 < 960),
      power_gap big (by decide : 960 < 980) (by norm_num : (3:ℝ) ≤ 3000)]
  have bg := (pow_le_pow_right₀ oz (by decide : 400 ≤ 960)).trans_lt gg
  have cost : ((⌊1/p.β⌋₊:ℝ)+1)*z^960 ≤ z^980/2 := by
    refine (mul_le_mul_of_nonneg_right cnt (by positivity : 0 ≤ z^960)).trans ?_
    rw [← pow_add]
    linarith only [power_gap big (by decide : 962 < 980) (by norm_num : (2:ℝ) ≤ 3000)]
  obtain ⟨S,s,l,D,card,r⟩ := pieces_finite v test f nz.le (by positivity) (by positivity)
    cap sub bg gg cost
  refine ⟨S,s,l.trans ?_,D,card.trans (Nat.floor_le_ceil _),r⟩
  have sum : z^400 + z^980 + z^960 ≤ 3*z^980 := by linarith only [bg,gg,power_large big (by decide : 0 < 980)]
  refine (mul_le_mul cnt sum (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm, ← pow_add]
  exact power_gap big (by decide) (by norm_num)

/-- Lemma 7(ii), with the manuscript's degree, connectivity and loss bounds. -/
theorem sampling_pieces {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ W ⊆ d.O, ∃ S ⊆ W, ((W \ S).card:ℝ) ≤ (t:ℝ)^(0.99:ℝ) ∧
      ∃ D : Finset Names, D.card ≤ ⌈1/p.β⌉₊ ∧
        StrongParts d.G S D ((t:ℝ)^(0.98:ℝ)/2) ((t:ℝ)^(0.96:ℝ)) := by
  filter_upwards [scale_large 3000] with t big
  intro ht p F U d v small W sub
  obtain ⟨nr,hr,rank,_,_,sz⟩ := scale_budget hd hs ht big small
  have r := split_scale big v nr hr rank sz (test_bounds hd ht big sz) sub
  rw [scale_pow ht 990,scale_pow ht 980,scale_pow ht 960] at r
  norm_num at r ⊢
  exact r
end
end AHC.State.Sample
