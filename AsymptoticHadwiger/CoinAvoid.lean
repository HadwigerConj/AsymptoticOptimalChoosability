import AsymptoticHadwiger.CoinReads

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

variable {B C : Finset β} {bad : β → Finset α → Prop} {q : ℝ} {x : β}

def avoids (bad : β → Finset α → Prop) (B : Finset β) (S : Finset α) :=
  ∀ x ∈ B, ¬bad x S

theorem prob_nn (v : Valid I p) (E : Finset α → Prop) : 0 ≤ prob I p E :=
  (avg_const I p 0).symm.le.trans (v.mono fun _ _ => flag_nn _)

theorem prob_mono (v : Valid I p) (h : ∀ S ⊆ I, E S → D S) :
    prob I p E ≤ prob I p D := by
  apply v.mono
  intro S s
  by_cases e : E S
  · rw [flag_true e,flag_true (h S s e)]
  rw [flag_false e]
  exact flag_nn _

theorem prob_witness (h : 0 < prob I p E) : ∃ S ⊆ I, E S := by
  by_contra! no
  have eq : prob I p E = avg I p (fun _ => 0) :=
    avg_eq (fun _ _ => rfl) fun S s => flag_false (no S s)
  rw [eq,avg_const] at h
  exact (lt_irrefl _ h)

theorem avoids_reads {J : β → Finset α} (r : ∀ x, Reads I (J x) (bad x)) (B : Finset β) :
    Reads I (B.biUnion J) (avoids bad B) := by
  intro S T u v e
  have eq (x : β) (m : x ∈ B) : bad x S = bad x T :=
    r x S T u v (fun i n => e i (mem_biUnion.mpr ⟨x,m,n⟩))
  exact propext ⟨fun h x m => by rw [← eq x m]; exact h x m,
    fun h x m => by rw [eq x m]; exact h x m⟩

/-- When C is the set of non-neighbours, sum the conditional failure
probabilities of the remaining events without changing C. -/
theorem compare_avoid (v : Valid I p)
    (few : ((B \ C).card:ℝ)*q ≤ 1/2)
    (h : ∀ x ∈ B \ C, prob I p (fun S => bad x S ∧ avoids bad C S) ≤
      q * prob I p (avoids bad C)) :
    prob I p (avoids bad C) / 2 ≤ prob I p (avoids bad B) := by
  let F (x : β) (S : Finset α) := bad x S ∧ avoids bad C S
  let D (S : Finset α) := ∃ x ∈ B \ C, F x S
  have z : prob I p D ≤ (1/2) * prob I p (avoids bad C) := by
    apply (v.union_bound (B \ C) F).trans
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right few (prob_nn v _)
  have e := v.except (avoids bad C) D
  have b : prob I p (avoids bad C) - prob I p D ≤ prob I p (avoids bad B) := by
    apply e.trans (prob_mono v ?_)
    intro S _ m x n f
    by_cases c : x ∈ C
    · exact m.1 x c f
    exact m.2 ⟨x,mem_sdiff.mpr ⟨n,c⟩,f,m.1⟩
  linarith only [z,b]

end
end AHC.Coin
