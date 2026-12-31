import AsymptoticHadwiger.PairGain
import AsymptoticHadwiger.SamplingPowers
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


/-- Adjacency from the projected tests gives both the nonneighbour
bound needed for pairing and the obstruction to sharing a row. -/
theorem pair_tests (av : Availability d p.q y a b k)
    (sub : W ⊆ d.O) (single : ∀ x ∈ W, Sampled d p.q y (insert x C))
    (small : C.card + 1 ≤ k) (mass : (2:ℝ)^(C.card + 1) ≤ a)
    (tests : ∀ K ∈ D, K ⊆ d.live ∧ Pass p.q p.θ d.E K)
    (adj : ∀ x ∈ W, ∀ v ∈ W, x ≠ v → PairBudget p d y C x v D → d.G.Adj x v) :
    PairTests p d W D b := by
  refine ⟨?_,tests,?_⟩
  · intro x m
    have size := card_insert_le x C
    have s := (single x m).start ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      size).trans mass) zero_le_one
    have t : nonadj d.G W x ⊆ avoid d p.q y 1 (insert x C) := by
      intro v n
      obtain ⟨l,e⟩ := mem_filter.mp n
      by_contra good
      have ne : x ≠ v := fun eq => fresh good (eq ▸ mem_insert_self _ C)
      have both := (s.add av.nq av.ny le_rfl (sub l) good).toSampled
      rw [insert_comm] at both
      exact e (adj x m v l ne (Or.inl both))
    exact (Nat.cast_le.mpr (card_le_card t)).trans (av.bound _ s (size.trans small))
  intro Q row x m u v n h ne pass
  exact row.edge _ u (sub m) _ h (mem_union_left _ (sub n)) (adj x m v n ne (Or.inr pass))

theorem pair_tests_scale (big : 3000 ≤ z) (vld : Extremal p F U d)
    (nr : 0 ≤ p.ρ) (hr : p.ρ ≤ z) (rank : (p.R:ℝ) ≤ z)
    (sub : W ⊆ d.O) (single : ∀ x ∈ W, Sampled d p.q (z^120) (insert x C))
    (mass : (2:ℝ)^(C.card + 1) ≤ z)
    (tests : ∀ K ∈ D, K ⊆ d.live ∧ Pass p.q p.θ d.E K)
    (adj : ∀ x ∈ W, ∀ v ∈ W, x ≠ v → PairBudget p d (z^120) C x v D → d.G.Adj x v) :
    PairTests p d W D (z^300) := by
  have hz : 0 < z := by linarith
  have av := choices (j:=1) (m:=300) big vld (by positivity : 0 ≤ z^120)
    le_rfl nr hr rank le_rfl (by decide)
  have k : ((C.card+1:ℕ):ℝ) < 2^(C.card+1) := by exact_mod_cast Nat.lt_two_pow_self (n:=C.card+1)
  rw [pow_one] at av
  exact pair_tests av sub single (Nat.le_floor (k.le.trans mass)) mass tests adj
end
end AHC.State.Sample
