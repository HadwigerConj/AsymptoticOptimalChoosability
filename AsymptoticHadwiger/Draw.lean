import AsymptoticHadwiger.Isolated
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}

open Coin Real
variable {l τ : ℝ} {T : Names}
variable {L : ℝ} {S : Finset (α ⊕ ℕ)} {i : α}
variable [DecidableEq α]


/-- Expectation of a function of a matching. The monotonicity test only
uses the values of the function on matchings in the specified family. -/
structure Draw (F : Finset α) (e : α → Names) where
  eval : (Finset α → ℝ) → ℝ
  const : ∀ c, eval (fun _ => c) = c
  mono : ∀ {f g}, (∀ M ⊆ F, DisjointEdges M e → f M ≤ g M) → eval f ≤ eval g
  add : ∀ f g, eval (fun M => f M + g M) = eval f + eval g

namespace Draw

def empty (F : Finset α) (e : α → Names) : Draw F e where
  eval f := f ∅
  const _ := rfl
  mono m := m ∅ (empty_subset _) (by simp [DisjointEdges])
  add _ _ := rfl

variable (d : Draw F e)

omit [DecidableEq α] in
theorem eval_sum {β : Type} (B : Finset β) (f : β → Finset α → ℝ) :
    d.eval (fun M => ∑ j ∈ B, f j M) = ∑ j ∈ B, d.eval (f j) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [d.const]
  | insert j B m ih =>
    simp only [sum_insert m,d.add,ih]

omit [DecidableEq α] in
theorem congr {f g : Finset α → ℝ} (h : ∀ M ⊆ F, DisjointEdges M e → f M = g M) :
    d.eval f = d.eval g :=
  le_antisymm (d.mono fun M m z => (h M m z).le) (d.mono fun M m z => (h M m z).ge)

def marginal (i : α) := d.eval (fun M => flag (i ∈ M))
def atom (J : Finset α) := d.eval (fun M => if M = J then 1 else 0)

theorem law (b : ∀ i ∈ F, (1-err)*a i ≤ d.marginal i) :
    Law F e a err d.atom := by
  constructor
  · intro J _
    rw [← d.const 0]
    exact d.mono (fun M _ _ => by split <;> norm_num)
  · intro J _ nz
    by_contra h
    apply nz
    rw [← d.const 0]
    apply d.congr
    intro M _ good
    exact if_neg (by rintro rfl; contradiction)
  · unfold atom
    rw [← d.eval_sum F.powerset (fun J M => if M = J then 1 else 0),← d.const 1]
    apply d.congr
    intro M m _
    simp [m,d.const]
  intro i hi
  refine (b i hi).trans (le_of_eq ?_)
  have eq (J : Finset α) : (if i ∈ J then d.atom J else 0) =
      d.eval (fun M => if M = J then flag (i ∈ J) else 0) := by
    by_cases n : i ∈ J <;> simp [atom,flag,n,d.const]
  simp_rw [eq]
  rw [← d.eval_sum F.powerset (fun J M => if M = J then flag (i ∈ J) else 0)]
  apply d.congr
  intro M m _
  simp [m]

end Draw
end
end AHC.Matching
