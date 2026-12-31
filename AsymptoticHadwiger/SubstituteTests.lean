import AsymptoticHadwiger.Substitutes
import AsymptoticHadwiger.ReachedCount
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

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}

namespace Designations
variable (s : Designations p d (z^120) δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


theorem substitute_tests (space : SamplingSpace p U z)
    (test : TestBounds p (z^120) z) (vld : Extremal p F U d) (room : Room p)
    (many : (2:ℝ)^⌈6/δ⌉₊ ≤ z)
    (info : ∀ x, Substitute p d (z^120) L C S (f 0) x →
      SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u x m₀ g)
    (qt : p.q = (z^30)⁻¹) (th : p.θ = (z^5)⁻¹)
    (maxCost : z^50 ≤ (p.t:ℝ)^(0.9:ℝ))
    (budget : z^999 ≤ (p.t:ℝ)^(0.99998:ℝ))
    (om : (Z.card:ℝ) ≤ z^996) :
    ∃ D, PairTests p d (substitutes p d (z^120) L C S (f 0)) D (z^300+1) ∧
      CutCosts p (z^120) (z^300+1) (z^50) Z D := by
  let V := substitutes p d (z^120) L C S (f 0)
  let D : Finset Names := {I₀.erase (f 0),I₁.erase (f 0),insert i I₂}
  have get (v) (m : v ∈ V) : Substitute p d (z^120) L C S (f 0) v := (mem_filter.mp m).2
  have edge (x) (m : x ∈ V) (v) (k : v ∈ V) (ne : x ≠ v)
      (b : PairBudget p d (z^120) S x v D) :=
    s.adjacent test vld room (get x m) (get v k) ne (info x (get x m)) (info v (get v k)) b
  have pass (K) (m : K ∈ D) : K ⊆ d.live ∧ Pass p.q p.θ d.E K := by
    obtain ⟨a,b,_⟩ := s.fixed_tests test vld K m
    exact ⟨a,b⟩
  have mass := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) s.small).trans many
  have vc : V ⊆ C := filter_subset _ _
  have single (x) (m : x ∈ V) := (get x m).1.sample
  have pairs := pair_tests_scale space.large vld space.nonneg space.rho space.rank
    (vc.trans s.setup.rules.sub) single mass pass edge
  have one : 1 ≤ z := by linarith only [space.large]
  have hz : 0 < z := zero_lt_one.trans_le one
  refine ⟨D,⟨fun x m => (pairs.few x m).trans (le_add_of_nonneg_right zero_le_one),
    pairs.tests,pairs.pair⟩,by positivity,?_,maxCost,(space.budget th om).trans budget⟩
  refine (test_cost space qt th ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 35 ≤ 50)) (by rw [qt]; positivity))
  · unfold D
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (by simp)) 1)
  intro K m
  have b : ((S.card+1:ℕ):ℝ) < 2^(S.card+1) := by exact_mod_cast Nat.lt_two_pow_self (n:=S.card+1)
  exact (Nat.cast_le.mpr (s.fixed_tests test vld K m).2.2).trans (b.le.trans mass)
end Designations
end
end AHC.State.Sample
