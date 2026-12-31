import AsymptoticHadwiger.CoinAvoid

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

variable {B C : Finset β} {bad : β → Finset α → Prop} {q : ℝ} {x : β}

open Real

theorem sum_reads {J : β → Finset α} {F : β → Finset α → ℝ}
    (r : ∀ x ∈ B, Reads I (J x) (F x)) :
    Reads I (B.biUnion J) (fun S => ∑ x ∈ B, F x S) := by
  intro S T s t e
  exact sum_congr rfl fun x m =>
    r x m S T s t (fun i n => e i (mem_biUnion.mpr ⟨x,m,n⟩))

theorem exp_sum {J : β → Finset α} {F : β → Finset α → ℝ}
    (p : α → ℝ) (sub : ∀ x ∈ B, J x ⊆ I) (r : ∀ x ∈ B, Reads I (J x) (F x))
    (d : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Disjoint (J x) (J y)) :
    avg I p (fun S => exp (∑ x ∈ B, F x S)) =
      ∏ x ∈ B, avg I p (fun S => exp (F x S)) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B n ih =>
    have u := subset_insert x B
    have m := mem_insert_self x B
    have a := fun y (b : y ∈ B) => r y (u b)
    have z : Disjoint (J x) (B.biUnion J) := by
      apply disjoint_left.mpr
      intro i h k
      obtain ⟨y,b,c⟩ := mem_biUnion.mp k
      exact disjoint_left.mp (d x m y (u b) (fun e => n (e.symm ▸ b))) h c
    simp only [sum_insert n,exp_add,prod_insert n]
    rw [avg_independent p (sub x m) ((r x m).comp exp) ((sum_reads a).comp exp) z,
      ih (fun y b => sub y (u b)) a (fun y b w c => d y (u b) w (u c))]

theorem half_mgf (v : Valid I p) (small : prob I p E ≤ q/2) :
    avg I p (fun S => exp ((1/2)*flag (E S))) ≤ exp (3*q/8) := by
  have a : exp ((1:ℝ)/2) ≤ 1 + 3/4 := by
    linarith only [quadratic (x := (1:ℝ)/2) (by norm_num)]
  have b : avg I p (fun S => exp ((1/2)*flag (E S))) ≤
      avg I p (fun S => 1 + 3/4*flag (E S)) := by
    apply v.mono
    intro S _
    by_cases h : E S
    · simpa [flag,h] using a
    simp [flag,h]
  apply b.trans
  rw [avg_add,avg_const,avg_mul]
  unfold prob at small
  linarith only [small,add_one_le_exp (3*q/8)]

/-- Chernoff's exponential moment argument for independent events.
The underlying sets of coins can have arbitrary cardinality. -/
theorem chernoff {J : β → Finset α} (v : Valid I p)
    (sub : ∀ x ∈ B, J x ⊆ I) (r : ∀ x ∈ B, Reads I (J x) (bad x))
    (d : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Disjoint (J x) (J y))
    (small : ∀ x ∈ B, prob I p (bad x) ≤ q/2) :
    prob I p (fun S => q*B.card < ∑ x ∈ B, flag (bad x S)) ≤
      exp (-(q*B.card)/8) := by
  let F (x : β) (S : Finset α) := (1/2)*flag (bad x S)
  have h (x : β) (m : x ∈ B) : Reads I (J x) (F x) :=
    (r x m).comp (fun P => (1/2)*flag P)
  have a : avg I p (fun S => exp (∑ x ∈ B, F x S)) ≤ exp ((B.card:ℝ)*(3*q/8)) := by
    rw [exp_sum p sub h d]
    apply (prod_le_prod (fun x _ => (avg_const _ _ 0).symm.le.trans (v.mono
      fun S _ => (exp_pos (F x S)).le)) (fun x m => half_mgf v (small x m))).trans
    rw [prod_const,exp_nat_mul]
  have pt : prob I p (fun S => q*B.card < ∑ x ∈ B, flag (bad x S)) ≤
      avg I p (fun S => exp (-(q*B.card)/2)*exp (∑ x ∈ B, F x S)) := by
    apply v.mono
    intro S _
    by_cases z : q*B.card < ∑ x ∈ B, flag (bad x S)
    · rw [flag_true z,← exp_add,one_le_exp_iff]
      unfold F
      rw [← mul_sum]
      linarith only [z]
    rw [flag_false z]
    positivity
  rw [avg_mul] at pt
  refine pt.trans ((mul_le_mul_of_nonneg_left a (exp_pos _).le).trans ?_)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end
end AHC.Coin
