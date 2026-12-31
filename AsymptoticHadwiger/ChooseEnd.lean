import AsymptoticHadwiger.FixedMates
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


variable {w : ℕ → ℝ}

theorem FirstPath.small (s : FirstPath d q y L P f n w r) :
    (P.card:ℝ) < (1+r)/(r-1) := by
  have b : (n:ℝ)+1 < (1+r)/(r-1) :=
    (s.line.number s.growth s.len s.left s.right).length_bound
  have sz : P.card ≤ n+1 := by
    rw [← s.eq,vertices]
    exact card_image_le.trans (le_of_eq (card_range _))
  exact lt_of_le_of_lt (by exact_mod_cast sz) b

theorem FirstPath.choose_end (s : FirstPath d p.q (z^120) L P f n w r)
    (hz : 3000 ≤ z) (v : Extremal p F U d) (room : Room p) (hr : 2 < p.L)
    (test : TestBounds p (z^120) z) (nr : 0 ≤ p.ρ) (rho : p.ρ ≤ z) (rank : (p.R:ℝ) ≤ z)
    (small : (U.card:ℝ) ≤ z^1001) (few : (2:ℝ)^(P.card+2) ≤ z)
    (fixed : ∀ u ∈ ({f 0,f n} : Names), u ∉ free →
      z^400 < (replacements d p.q (z^120) L (parity f n 1) u).card)
    (pieces : ∀ W ∈ D, Accessible d p.q (z^120) L P (parity f n 1) W (z^945))
    (count : (D.card:ℝ) ≤ z^2) :
    ∃ u ∈ ({f 0,f n} : Names), u ∈ free ∧ ∃ i ∈ misses d P, L i u ∧
      (∀ x ∈ P, L i x → x = u) ∧ ∀ W ∈ D, ∀ x ∈ W, ¬L i x := by
  have nz : 0 < z := by linarith
  have sides := parity_sides s.line s.eq
  have base : BasePath d p.q (z^120) L P (parity f n 0) (parity f n 1) ∅ :=
    ⟨sides,by simp,by simpa using sides.joined,by simpa using s.sample,
      by simp,by simp,s.full,by simpa using s.actual⟩
  let T := ({f 0,f n} : Names) \ free
  have sub : T ⊆ P := by
    intro x m
    rcases mem_insert.mp (mem_sdiff.mp m).1 with rfl|i
    · exact s.line.inside _ (Nat.zero_le _)
    rw [mem_singleton.mp i]
    exact s.line.inside _ le_rfl
  have c : T.card ≤ 2 := (card_le_card (show T ⊆ ({f 0,f n} : Names) from sdiff_subset)).trans
    ((card_insert_le _ _).trans (by simp))
  have avail := choices (m:=400) (j:=90) (y:=z^120) hz v (by positivity) le_rfl nr rho rank
    (by decide) (by decide)
  have cap : P.card+T.card ≤ ⌊z^90⌋₊ := by
    have k : ((P.card+2:ℕ):ℝ) < 2^(P.card+2) := by
      exact_mod_cast Nat.lt_two_pow_self (n:=P.card+2)
    have t : z ≤ z^90 := by
      simpa using pow_le_pow_right₀
        (by linarith : 1 ≤ z) (by decide : 1 ≤ 90)
    exact le_trans (by omega : P.card+T.card ≤ P.card+2) (Nat.le_floor ((k.le.trans few).trans t))
  obtain ⟨M,b,m,get⟩ := base.mates avail
    ((pow_le_pow_right₀ (by norm_num) (by omega : P.card+T.card ≤ P.card+2)).trans few)
    cap sub (fun u l => fixed u (mem_sdiff.mp l).1 (mem_sdiff.mp l).2)
  have a := card_union_le P M
  obtain ⟨i,l,o,r⟩ := b.missed_scale hz v room hr test nr rho rank small
    ((pow_le_pow_right₀ (by norm_num) (by omega : (P ∪ M).card ≤ P.card+2)).trans few)
    pieces count
  obtain ⟨u,e,h,private'⟩ := s.private_miss l
  refine ⟨u,e,?_,i,l,h,private',r⟩
  by_contra n
  obtain ⟨x,m,q⟩ := get u (mem_sdiff.mpr ⟨e,n⟩)
  exact o x m (q i l.1 h)
end
end AHC.State.Sample
