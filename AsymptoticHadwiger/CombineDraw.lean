import AsymptoticHadwiger.Draw
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}

open Coin Real
variable {l τ : ℝ} {T : Names}
variable {L : ℝ} {S : Finset (α ⊕ ℕ)} {i : α}
variable [DecidableEq α]


theorem extend_disjoint {M : Finset α} (m : M ⊆ live F e a q τ L S)
    (good : DisjointEdges M e) : DisjointEdges (kept F e S ∪ M) e := by
  intro i hi j hj n
  rcases mem_union.mp hi with b|b <;> rcases mem_union.mp hj with c|c
  · exact kept_disjoint F e S i b j c n
  · exact kept_live b (m c)
  · exact (kept_live c (m b)).symm
  exact good i b j c n

variable (h : Slack V F e a r q l) (nt : 0 ≤ τ) (pl : 0 < l)
    (d : ∀ S, Draw (live F e a q τ L S) e)

def combine (h : Slack V F e a r q l) (nt : 0 ≤ τ) (pl : 0 < l)
    (d : ∀ S, Draw (live F e a q τ L S) e) : Draw F e where
  eval f := avg (F.disjSum V) (select (rate F e a τ l))
    (fun S => (d S).eval (fun M => f (kept F e S ∪ M)))
  const c := by simp only [Draw.const,avg_const]
  mono b := by
    apply (valid_select (h.rates nt pl).nn).mono
    intro S _
    apply (d S).mono
    intro M m good
    exact b _ (union_subset kept_sub (m.trans live_sub)) (extend_disjoint m good)
  add f g := by simp only [Draw.add,avg_add]

include h nt pl in
theorem combined_bound (mi : i ∈ F) {b : ℝ}
    (next : ∀ S, i ∈ live F e a q τ L S → b ≤ (d S).marginal i) :
    prob (F.disjSum V) (select (rate F e a τ l)) (fun S => i ∈ kept F e S) +
    b * prob (F.disjSum V) (select (rate F e a τ l)) (fun S => i ∈ live F e a q τ L S) ≤
    (combine h nt pl d).marginal i := by
  unfold prob
  rw [← avg_mul,← avg_add]
  apply (valid_select (h.rates nt pl).nn).mono
  intro S _
  change flag (i ∈ kept F e S) + b * flag (i ∈ live F e a q τ L S) ≤
    (d S).eval (fun M => flag (i ∈ kept F e S ∪ M))
  by_cases u : i ∈ kept F e S
  · have n : i ∉ live F e a q τ L S := by
      intro v
      obtain ⟨x,hx⟩ := (h.rank _ mi).1
      exact disjoint_left.mp (kept_live u v) hx hx
    simp [flag,n,u,Draw.const]
  rw [flag_false u,zero_add]
  simp only [mem_union,u,false_or]
  by_cases v : i ∈ live F e a q τ L S
  · rw [flag_true v,mul_one]
    exact next S v
  rw [flag_false v,mul_zero,← (d S).const 0]
  exact (d S).mono (fun _ _ _ => flag_nn _)
end
end AHC.Matching
