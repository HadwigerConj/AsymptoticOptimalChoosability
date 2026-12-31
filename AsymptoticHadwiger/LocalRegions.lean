import AsymptoticHadwiger.LocalOrder
import AsymptoticHadwiger.LocalCover
import AsymptoticHadwiger.LocalScale

namespace AHC.Local
open Finset Coin
noncomputable section

open Filter Real
variable {t R : ℕ} {ε ζ : ℝ}

/-- Explicit bounds, uniform for all integer radii up to t. The same
number of trimming steps works for every graph and every such radius. -/
theorem regions (p : 0 < ε) (e : ε ≤ 1) (z : 3*ε ≤ ζ)
    (big : 100 ≤ (t:ℝ)) (scale : 100 ≤ ε*t) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ 50/ε * log t ∧ ∀ R ≤ t,
      ∀ {V : Type} [Fintype V] (F : SimpleGraph V), HadAtMost F t →
        Nonempty (Partition F (2*R) (8*(n*(2*R))) (8*(n*(2*R))+2*R+8*(n*(2*R))) ζ) := by
  classical
  obtain ⟨n,hn,ub,l,g⟩ := length_choice p e big scale
  refine ⟨n,hn,ub,?_⟩
  intro R rt V _ F minor
  obtain ⟨o,h⟩ := thin_order minor
  exact (h.sparse (n*(2*R))).partition hn p e z (cover_condition p big scale rt l g)

def AtScale (t R : ℕ) (C ζ : ℝ) : Prop :=
  ∃ d b : ℕ, (d:ℝ) ≤ C * R * log t ∧ (b:ℝ) ≤ C * R * log t ∧
    ∀ {V : Type} [Fintype V] (F : SimpleGraph V), HadAtMost F t →
      Nonempty (Partition F (2*R) d b ζ)

theorem uniform_partition (p : 0 < ε) (e : ε ≤ 1) (z : 3*ε ≤ ζ)
    (big : 100 ≤ (t:ℝ)) (scale : 100 ≤ ε*t) (rt : R ≤ t) :
    AtScale t R (1700/ε) ζ := by
  obtain ⟨n,hn,u,h⟩ := regions p e z big scale
  refine ⟨_,_,?_,?_,h R rt⟩
  all_goals
    have b := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) R)
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    have a := mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α := ℝ) R)
    push_cast
    field_simp at b ⊢
    nlinarith only [b,mul_le_mul_of_nonneg_right a p.le,mul_nonneg p.le
      (Nat.cast_nonneg (α := ℝ) R)]

/-- Lemma 27. The threshold is independent of the graph. -/
theorem local_partition (pos : 0 < ζ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t : ℕ in atTop, ∀ R ≤ t, AtScale t R C ζ := by
  obtain ⟨ε,p,e,z⟩ := parameters pos
  refine ⟨1700/ε,by positivity,?_⟩
  have lim : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop 100,lim.eventually_ge_atTop (100/ε)] with t h a
  have scale := (div_le_iff₀ p).mp a
  exact fun _ rt => uniform_partition p e z h (by rwa [mul_comm]) rt

theorem fixed_radius (pos : 0 < ζ) : ∃ C : ℝ, 0 < C ∧
    ∀ R : ℕ, ∀ᶠ t : ℕ in atTop, AtScale t R C ζ := by
  obtain ⟨C,p,h⟩ := local_partition pos
  refine ⟨C,p,fun R => ?_⟩
  filter_upwards [h,eventually_ge_atTop R] with t b rt
  exact b R rt

end
end AHC.Local
