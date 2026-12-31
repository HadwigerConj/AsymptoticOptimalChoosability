import AsymptoticHadwiger.RootControl
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}

variable {A D : Finset (Roots S t)} {reward : Roots S t → ℝ}

/-- Loss from discarding listed roots and from the selection threshold. -/
theorem skipped (hd : 0 < ξ) (few : 4*(D.card:ℝ) ≤ ξ*A.card)
    (nonneg : ∀ j ∈ A, 0 ≤ reward j)
    (upper : ∀ j ∈ A, rootWeight G S t w I j ≤ 2)
    (take : ∀ j ∈ A, j ∉ D → 2*ξ ≤ rootWeight G S t w I j →
      rootWeight G S t w I j ≤ reward j) :
    (∑ j ∈ A, rootWeight G S t w I j) ≤ (∑ j ∈ A, reward j) + 5/2*ξ*A.card := by
  have point (j) (m : j ∈ A) :
      rootWeight G S t w I j ≤ reward j + 2*ξ + if j ∈ D then (2:ℝ) else 0 := by
    by_cases e : j ∈ D
    · rw [if_pos e]
      linarith only [hd,nonneg j m,upper j m]
    rw [if_neg e]
    by_cases b : 2*ξ ≤ rootWeight G S t w I j
    · linarith only [hd,take j m e b]
    linarith only [b,nonneg j m]
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  have b : A.filter (· ∈ D) ⊆ D := fun _ h => (mem_filter.mp h).2
  linarith only [few,show ((A.filter (· ∈ D)).card:ℝ) ≤ D.card from Nat.cast_le.mpr (card_le_card b)]

theorem LocalBound.reward_average (a : LocalBound G X E m z)
    (ht : 0 < t) (hd : 0 < ξ) (hL : 2 ≤ L) (hs : L ≤ 11/5) (size : S.card ≤ t)
    (sub : I ⊆ positive X z) (legal : Legal G E I) {level : ℝ}
    (score : level - ξ ≤ ∑ v ∈ I, adjusted G S L t z v)
    (big : ξ*t ≤ (A.card:ℝ))
    (near : ∀ v ∈ X, |deviation (incidence G S t) (frequency G S t) A v| < ξ^2*t/2)
    (few : 4*(D.card:ℝ) ≤ ξ*A.card)
    (nonneg : ∀ j ∈ A, 0 ≤ reward j)
    (take : ∀ j ∈ A, j ∉ D → 2*ξ ≤ rootWeight G S t (adjusted G S L t z) I j →
      rootWeight G S t (adjusted G S L t z) I j ≤ reward j) :
    A.card * (L*(level-1)-6*ξ) ≤ ∑ j ∈ A, reward j := by
  have miss := skipped hd few nonneg (fun j _ => (a.root_bounds ht hL size sub legal j).2) take
  have pos (v) (m : v ∈ I) : 0 ≤ adjusted G S L t z v :=
    (mem_filter.mp (sub m)).2.le.trans (adjusted_bounds ht hL size (mem_filter.mp (sub m)).2.le).1
  have control := remaining_average ht hd (sub.trans (show positive X z ⊆ X from filter_subset _ _))
    pos (a.adjusted_sum ht hL size sub legal) big near
  have avg := a.average ht hL size sub legal
  have l : 0 ≤ L := by linarith
  have n : 0 ≤ (A.card:ℝ) := Nat.cast_nonneg _
  linarith only [miss,(abs_le.mp control).1,mul_le_mul_of_nonneg_left avg n,
    mul_le_mul_of_nonneg_left score (mul_nonneg n l),
    mul_le_mul_of_nonneg_right hs (mul_nonneg hd.le n),mul_nonneg hd.le n]
end
end AHC.Earlier
