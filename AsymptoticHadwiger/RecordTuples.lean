import AsymptoticHadwiger.Basic
import Mathlib.Data.Fintype.BigOperators
namespace AHC.Records
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {A B S U T : Finset V} {v : V} {k t n b l : ℕ}
  {σ γ C d ρ : ℝ}


def tuples (A : Finset V) (l : ℕ) : Finset (Fin l → V) := Fintype.piFinset fun _ => A

@[simp] theorem tuples_card (A : Finset V) (l : ℕ) :
    (tuples A l).card = A.card^l := Fintype.card_piFinset_const A l

@[simp] theorem in_tuples {f : Fin l → V} : f ∈ tuples A l ↔ ∀ i, f i ∈ A :=
  Fintype.mem_piFinset

def count {ι : Type} (D : Finset ι) (p : ι → Prop) := (D.filter p).card

theorem double {ι : Type} (D : Finset ι) (A : Finset V) (R : ι → V → Prop) :
    ∑ i ∈ D, (count A (R i):ℝ) = ∑ v ∈ A, (count D (fun i => R i v):ℝ) := by
  simp only [count,← sum_boole]
  rw [sum_comm]

theorem at_least_half (A : Finset V) (f : V → ℝ) (r : ℝ) (p : 0 < r)
    (nn : ∀ x, 0 ≤ f x) (avg : (∑ x ∈ A, f x) ≤ A.card*(r/2)) :
    (A.card:ℝ)/2 ≤ count A (fun v => f v ≤ r) := by
  let good (v : V) := f v ≤ r
  have low : ∑ _x ∈ A.filter (fun v => ¬good v), r ≤ ∑ x ∈ A, f x := by
    rw [sum_filter]
    refine sum_le_sum ?_
    intro x _
    split
    · exact le_of_not_ge (by assumption)
    exact nn x
  rw [sum_const,nsmul_eq_mul] at low
  have eq : ((A.filter good).card:ℝ)+(A.filter (fun v => ¬good v)).card = A.card :=
    by exact_mod_cast card_filter_add_card_filter_not (s:=A) (p:=good)
  change (A.card:ℝ)/2 ≤ (A.filter good).card
  apply le_of_mul_le_mul_right _ p
  linarith only [low,avg,congrArg (fun u => u*r) eq]

def common (G : SimpleGraph V) (B : Finset V) (f : Fin l → V) :=
  count B fun x => ∀ i, G.Adj x (f i)

theorem tuples_bound (G : SimpleGraph V) (A B : Finset V) (l : ℕ) (_p : 0 ≤ ρ)
    (few : ∀ x ∈ B, (count A (G.Adj x):ℝ) ≤ ρ*A.card) :
    ∑ f ∈ tuples A l, (common G B f:ℝ) ≤ B.card*ρ^l*(tuples A l).card := by
  unfold common
  rw [double]
  have each (x : V) :
      count (tuples A l) (fun f => ∀ i, G.Adj x (f i)) = (count A (G.Adj x))^l := by
    unfold count
    rw [← tuples_card]
    congr 1
    ext f
    simp only [mem_filter,in_tuples,forall_and]
  calc
    _ ≤ ∑ _x ∈ B, (ρ*A.card)^l := by
      refine sum_le_sum ?_
      intro x e
      rw [each,Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (few x e) _
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_pow,tuples_card,Nat.cast_pow,mul_assoc]
end
end AHC.Records
