import AsymptoticHadwiger.Influence
import AsymptoticHadwiger.Matchings
namespace AHC.Matching
open Finset State
noncomputable section
variable {α : Type} {F : Finset α} {V : Names} {e : α → Names}
  {a w : α → ℝ} {q err : ℝ} {r : ℕ}

open Coin Real
variable {l τ : ℝ} {T : Names}

/-- At each round allow a factor l on the degree bounds. -/
structure Slack (V : Names) (F : Finset α) (e : α → Names) (a : α → ℝ)
    (r : ℕ) (q l : ℝ) : Prop where
  nn : ∀ i ∈ F, 0 ≤ a i
  sub : ∀ i ∈ F, e i ⊆ V
  rank : ∀ i ∈ F, (e i).Nonempty ∧ (e i).card ≤ r
  bound : ∀ T, T.Nonempty → degree F e a T ≤ l * price q T

theorem Fractional.slack (h : Fractional V F e a r q) (nq : 0 ≤ q) :
    Slack V F e a r q 1 := by
  refine ⟨h.nn,h.sub,h.rank,?_⟩
  intro T ne
  rw [one_mul]
  by_cases b : ∃ i ∈ F, T ⊆ e i
  · obtain ⟨i,m,s⟩ := b
    exact h.bound _ (s.trans (h.sub i m)) ne ((card_le_card s).trans (h.rank i m).2)
  have z : degree F e a T = 0 := sum_eq_zero fun i m =>
    if_neg (fun s => b ⟨i,m,s⟩)
  rw [z]
  exact pow_nonneg nq _

def part (e : α → Names) (T : Names) (i : α) := e i \ T

def portion (e : α → Names) (a : α → ℝ) (q : ℝ) (T : Names) (i : α) :=
  (if T ⊆ e i then a i else 0) / price q T

theorem portions (e : α → Names) (a : α → ℝ) (q : ℝ) (T : Names) (F : Finset α)
    {v : ℕ} (n : v ∉ T) :
    hazard F (portion e a q T) (fun i => v ∈ part e T i) =
      degree F e a (insert v T) / price q T := by
  unfold hazard degree
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases m : v ∈ e i <;> simp [part,portion,flag,n,m,insert_subset_iff,div_eq_mul_inv]

theorem Slack.family (h : Slack V F e a r q l) (pq : 0 < q) (nl : 0 ≤ l) (ne : T.Nonempty) :
    Family F (part e T) (portion e a q T) V r l (l*q) := by
  have z : 0 < price q T := pow_pos pq _
  refine ⟨?_,fun i m => sdiff_subset.trans (h.sub i m),
    fun i m => (card_le_card sdiff_subset).trans (h.rank i m).2,?_,?_⟩
  · intro i m
    exact div_nonneg (by split <;> simp [h.nn i m]) z.le
  · unfold portion
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ z).mpr (h.bound T ne)
  intro v
  by_cases n : v ∈ T
  · simp [hazard,part,flag,n,mul_nonneg nl pq.le]
  rw [portions e a q T F n, div_le_iff₀ z]
  refine (h.bound _ (insert_nonempty v T)).trans ?_
  have c := card_pos.mpr ne
  rw [price,price,card_insert_of_notMem n,
    show T.card + 1 - 1 = T.card - 1 + 1 by omega,pow_succ]
  exact le_of_eq (by ring)

theorem degree_single (F : Finset α) (e : α → Names) (a : α → ℝ) (v : ℕ) :
    degree F e a {v} = hazard F a (fun i => v ∈ e i) := by
  simp [degree,hazard,flag,mul_ite]

theorem degree_pair (F : Finset α) (e : α → Names) (a : α → ℝ) (v w : ℕ) :
    degree F e a {v,w} = hazard F a (fun i => v ∈ e i ∧ w ∈ e i) := by
  simp [degree,hazard,flag,mul_ite,insert_subset_iff]
end
end AHC.Matching
