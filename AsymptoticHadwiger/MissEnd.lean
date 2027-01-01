import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.ChooseEnd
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


open Filter

/-- Lemma 13. Only the lower bounds needed for sampling are retained.
The pieces in Section 4 have degree at least t^0.98/3, tolerate t^0.95
deletions and have at least t^0.948 members of each class present. -/
theorem miss_end_of_rates {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    let a := (t:ℝ)^(0.945:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {P : Names} {f : ℕ → ℕ} {n : ℕ} {free : Names} {D : Finset Names},
    FirstPath d p.q y L P f n (rounded p d) (1+δ) →
    (∀ u ∈ ({f 0,f n} : Names), u ∉ free →
       (t:ℝ)^(0.4:ℝ) < (replacements d p.q y L (parity f n 1) u).card) →
    D.card ≤ ⌈1/p.β⌉₊ →
    (∀ W ∈ D, Region d W a) →
    (∀ W ∈ D, ∀ u ∈ parity f n 1, ∀ x ∈ W, ¬d.G.Adj u x) →
    (∀ W ∈ D, ∀ i ∈ d.A, (contact L W i).Nonempty → a ≤ (contact L W i).card) →
    (∀ W ∈ D, ∀ i ∈ d.A, ∀ x ∈ W, L i x → x ∉ exceptional d p.q y i → d.G.Adj x i) →
    ∃ u ∈ ({f 0,f n} : Names), u ∈ free ∧ ∃ i ∈ misses d P, L i u ∧
      (∀ x ∈ P, L i x → x = u) ∧
      ∀ W ∈ D, a ≤ (hood d.G W u).card → ∀ x ∈ W, ¬L i x := by
  let c := (1+(1+δ))/((1+δ)-1)
  filter_upwards [rates₀.big,rates₀.ends,rates₀.room hd hs]
    with t big many room
  intro ht p y a F U d v small L P f n free D path fixed count reg off freq act
  obtain ⟨nr,rho,rank,un,ln,sz⟩ := scale_budget hd hs ht big small
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have ea : a = scale t^945 := by unfold a; rw [scale_pow ht]; norm_num
  have eb : (t:ℝ)^(0.4:ℝ) = scale t^400 := by rw [scale_pow ht]; norm_num
  have l : P.card ≤ ⌈c⌉₊ := Nat.cast_le.mp (path.small.le.trans (Nat.le_ceil c))
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_right l 2)).trans many
  rw [ey] at path fixed act
  rw [eb] at fixed
  let A := D.filter fun W => a ≤ (near d.G P W).card
  have enough (W) (m : W ∈ A) :
      Accessible d p.q (scale t^120) L P (parity f n 1) W (scale t^945) := by
    obtain ⟨w,h⟩ := mem_filter.mp m
    rw [← ea]
    exact ⟨reg W w,off W w,h,freq W w,act W w⟩
  have ca : (A.card:ℝ) ≤ scale t^2 :=
    (Nat.cast_le.mpr ((card_filter_le _ _).trans count)).trans ln
  have gt : 2 < p.L := lt_add_of_pos_right (2:ℝ) hd
  obtain ⟨u,m,e,i,k,b,s,j⟩ := path.choose_end big v (room ht) gt
    (test_bounds hd ht big sz) nr rho rank un few fixed enough ca
  refine ⟨u,m,e,i,k,b,s,?_⟩
  have pu : u ∈ P := by
    rcases mem_insert.mp m with rfl|h
    · exact path.line.inside _ (Nat.zero_le _)
    rw [mem_singleton.mp h]
    exact path.line.inside _ le_rfl
  intro W w reach
  have inc : hood d.G W u ⊆ near d.G P W := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,u,pu,b⟩
  exact j W (mem_filter.mpr ⟨w,reach.trans (Nat.cast_le.mpr (card_le_card inc))⟩)

theorem miss_end {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    let a := (t:ℝ)^(0.945:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {P : Names} {f : ℕ → ℕ} {n : ℕ} {free : Names} {D : Finset Names},
    FirstPath d p.q y L P f n (rounded p d) (1+δ) →
    (∀ u ∈ ({f 0,f n} : Names), u ∉ free →
       (t:ℝ)^(0.4:ℝ) < (replacements d p.q y L (parity f n 1) u).card) →
    D.card ≤ ⌈1/p.β⌉₊ →
    (∀ W ∈ D, Region d W a) →
    (∀ W ∈ D, ∀ u ∈ parity f n 1, ∀ x ∈ W, ¬d.G.Adj u x) →
    (∀ W ∈ D, ∀ i ∈ d.A, (contact L W i).Nonempty → a ≤ (contact L W i).card) →
    (∀ W ∈ D, ∀ i ∈ d.A, ∀ x ∈ W, L i x → x ∉ exceptional d p.q y i → d.G.Adj x i) →
    ∃ u ∈ ({f 0,f n} : Names), u ∈ free ∧ ∃ i ∈ misses d P, L i u ∧
      (∀ x ∈ P, L i x → x = u) ∧
      ∀ W ∈ D, a ≤ (hood d.G W u).card → ∀ x ∈ W, ¬L i x :=
  miss_end_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))
end
end AHC.State.Sample
