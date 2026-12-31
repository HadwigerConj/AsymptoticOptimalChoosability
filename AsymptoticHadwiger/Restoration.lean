import AsymptoticHadwiger.Weighted
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

variable {f : V → ℝ} {r : ℝ}

/-- On the contracted graph w gives the weight of each surviving
vertex or group, f is the level at group creation and r the final level. -/
def restored (S : Finset V) (w f : V → ℝ) (r : ℝ) (v : V) :=
  if v ∈ S then max 0 (w v + r - f v) else w v

structure Restoration (G : SimpleGraph V) (S : Finset V) (E : Multiset (Finset V))
    (w f : V → ℝ) (r : ℝ) : Prop where
  pos : 1 ≤ r
  cap : r ≤ 2
  nonneg : ∀ v, v ∉ S → 0 ≤ w v
  clique : G.IsClique ↑S
  ordinary : ∀ I, Legal G E I → (∑ v ∈ I \ S, w v) ≤ r
  group : ∀ I, Legal G E I → ∀ v ∈ I ∩ S, w v + (∑ u ∈ I \ S, w u) ≤ f v

namespace Restoration
variable (a : Restoration G S E w f r)
include a

theorem bound (legal : Legal G E I) : ∑ v ∈ I, restored S w f r v ≤ r := by
  rw [← sum_sdiff (show I ∩ S ⊆ I from inter_subset_left)]
  have diff : I \ (I ∩ S) = I \ S := by ext; simp
  rw [diff,sum_congr (s₁:=I \ S) (f:=restored S w f r) (g:=w) rfl
    (fun _ h => if_neg (mem_sdiff.mp h).2)]
  have b := a.ordinary _ legal
  rcases (I ∩ S).eq_empty_or_nonempty with e|⟨v,m⟩
  · rwa [e,sum_empty,add_zero]
  have eq : I ∩ S = {v} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨m,?_⟩
    intro u h
    by_contra ne
    exact legal.1 (mem_inter.mp h).1 (mem_inter.mp m).1 ne
      (a.clique (mem_inter.mp h).2 (mem_inter.mp m).2 ne)
  rw [eq,sum_singleton,restored,if_pos (mem_inter.mp m).2,add_max,add_zero]
  exact max_le b (by linarith only [a.group _ legal _ m])

theorem dual : Dual G E (fun v => restored S w f r v / r) := by
  have h : 0 < r := lt_of_lt_of_le zero_lt_one a.pos
  constructor
  · intro v
    apply div_nonneg _ h.le
    unfold restored
    split
    · exact le_max_left _ _
    exact a.nonneg _ (by assumption)
  intro I legal
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ h,one_mul]
  exact a.bound legal

theorem cost_bound [Fintype V] [DecidableEq V]
    (test : objective S 2 (fun v => restored S w f r v / r) ≤ (L+ξ)*t) :
    (∑ v ∈ univ \ S, w v) + 2*∑ v ∈ S, max 0 (w v+r-f v) ≤ (L+ξ)*t*r := by
  have h : 0 < r := lt_of_lt_of_le zero_lt_one a.pos
  have eq : (∑ v ∈ univ \ S, w v) + 2*∑ v ∈ S, max 0 (w v+r-f v) =
      objective S 2 (fun v => restored S w f r v / r)*r := by
    rw [objective,add_mul,mul_assoc,Finset.sum_mul,Finset.sum_mul]
    congr 1
    · refine sum_congr rfl ?_
      intro v m
      rw [div_mul_cancel₀ _ h.ne',restored,if_neg (mem_sdiff.mp m).2]
    congr 1
    refine sum_congr rfl ?_
    intro v m
    rw [div_mul_cancel₀ _ h.ne',restored,if_pos m]
  exact eq.trans_le (mul_le_mul_of_nonneg_right test h.le)
end Restoration
end
end AHC.Earlier
