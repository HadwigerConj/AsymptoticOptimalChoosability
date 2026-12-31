import AsymptoticHadwiger.RootReward
namespace AHC.Earlier
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {E : Multiset (Finset V)}
  {X S I J : Finset V} {m t : ℕ} {L ξ : ℝ} {w z : V → ℝ} {v : V}


variable {σ : Type}

/-- The selected-weight estimate in Lemma 23. The state gain is
selected weight minus the sum of the targets. The search may stop
early, leaving all further targets zero. -/
theorem selected_weight (a : LocalBound G X E m z)
    (ht : 0 < t) (hd : 0 < ξ) (hs : ξ ≤ 1) (hL : 2 ≤ L) (hu : L ≤ 11/5)
    (size : S.card ≤ t) (order : 1024*(X.card:ℝ) ≤ ξ^9*(t:ℝ)^2)
    (q : Search σ (Roots S t)) {s : σ} (initial : q.valid univ s)
    (rule : ∀ A u, q.valid A u → ξ*t ≤ (A.card:ℝ) →
      q.target A u = 0 ∨ ∃ (I : Finset V) (D : Finset (Roots S t)) (b : ℝ),
        I ⊆ positive X z ∧ Legal G E I ∧ b - ξ ≤ ∑ v ∈ I, adjusted G S L t z v ∧
        q.target A u = L*(b-1) ∧ 4*(D.card:ℝ) ≤ ξ*A.card ∧
        ∀ j ∈ A, j ∉ D → 2*ξ ≤ rootWeight G S t (adjusted G S L t z) I j →
          rootWeight G S t (adjusted G S L t z) I j ≤ q.reward A u j) :
    ∃ u, q.valid ∅ u ∧ q.gain s - 10*ξ*t ≤ q.gain u := by
  apply q.order hd hs ht (roots_card size) order
    (fun v _ j => frequency_bounds G ht size v j)
    (fun v _ => incidence_mean G S ht v) _ initial
  intro A u valid big near
  have pos (j) (m : j ∈ A) := ((q.range A u valid).2 j m).1
  rcases rule A u valid big with done|⟨I,D,b,sub,legal,score,e,few,get⟩
  · rw [done]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
      (sum_nonneg pos)
  rw [e]
  exact a.reward_average ht hd hL hu size sub legal score big near few pos get
end
end AHC.Earlier
