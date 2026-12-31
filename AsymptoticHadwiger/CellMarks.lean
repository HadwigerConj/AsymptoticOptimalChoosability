import AsymptoticHadwiger.CellCore

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable {d : Sizes} {P M : V → Finset V} {q : ℝ}

variable [DecidableEq V]

structure Marked (G : SimpleGraph V) (H A : Finset V) (P M : V → Finset V) (d : Sizes) :
    Prop where
  card : ∀ i ∈ A, (M i).card = d.b
  sub : ∀ i ∈ A, M i ⊆ H
  contact : ∀ i ∈ A, ∀ w ∈ M i, ∃ v ∈ P i, G.Adj v w
  load : ∀ w ∈ H, (owners A M w).card ≤ d.M

def full (d : Sizes) (H A : Finset V) (M : V → Finset V) :=
  H.filter fun w => d.M ≤ (owners A M w).card

theorem Marked.total (h : Marked G H A P M d) :
    (∑ w ∈ H, ((owners A M w).card:ℝ)) = A.card * (d.b:ℝ) := by
  rw [← total_incidence h.sub]
  rw [sum_congr rfl (g := fun _ => (d.b:ℝ)) (fun i m => by rw [h.card i m]),
    sum_const,nsmul_eq_mul]

theorem Marked.saturated (h : Marked G H A P M d) (l : A.card ≤ d.L)
    (p : 0 < d.M) : ((full d H A M).card:ℝ) ≤ d.marks/d.M := by
  apply (le_div_iff₀ (by exact_mod_cast p : 0 < (d.M:ℝ))).mpr
  rw [← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ w ∈ full d H A M, ((owners A M w).card:ℝ) :=
      sum_le_sum fun w m => Nat.cast_le.mpr (mem_filter.mp m).2
    _ ≤ ∑ w ∈ H, ((owners A M w).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ d.marks := by
      rw [h.total]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (by positivity)

theorem Marked.retained (h : Marked G H A P M d) (l : A.card = d.L)
    (c : Core G H E d C) :
    d.marks/2 ≤ ∑ w ∈ C, ((owners A M w).card:ℝ) := by
  let f := fun w => ((owners A M w).card:ℝ)
  have b : (∑ w ∈ H \ C, f w) ≤ d.marks/2 := by
    refine (sum_le_sum fun w m => (Nat.cast_le.mpr
      (h.load w (mem_sdiff.mp m).1) : f w ≤ (d.M:ℝ))).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm,card_sdiff_of_subset c.sub,
      Nat.cast_sub (card_le_card c.sub)]
    exact c.lost
  have eq : ∑ w ∈ H, f w = d.marks := by exact h.total.trans (by rw [l]; rfl)
  change d.marks/2 ≤ ∑ w ∈ C, f w
  linarith only [b,eq,sum_sdiff c.sub (f := f)]

def change (P : V → Finset V) (x : V) (S : Finset V) (i : V) :=
  if i = x then S else P i

@[simp] theorem change_self (P : V → Finset V) (x : V) (S : Finset V) : change P x S x = S :=
  if_pos rfl

theorem change_old (m : y ∈ A) (out : x ∉ A) (P : V → Finset V) (S : Finset V) :
    change P x S y = P y := if_neg (fun h : y = x => out (h ▸ m))

theorem Marked.add (h : Marked G H A P M d) (out : x ∉ A)
    (size : T.card = d.b) (sub : T ⊆ H)
    (touch : ∀ w ∈ T, w ∉ full d H A M ∧ ∃ v ∈ S, G.Adj v w) :
    Marked G H (insert x A) (change P x S) (change M x T) d := by
  constructor
  · intro i m
    rcases mem_insert.mp m with rfl|a
    · simpa using size
    rw [change_old a out,h.card i a]
  · intro i m
    rcases mem_insert.mp m with rfl|a
    · simpa using sub
    rw [change_old a out]
    exact h.sub _ a
  · intro i m
    rcases mem_insert.mp m with rfl|a
    · rw [change_self,change_self]
      exact fun w m => (touch w m).2
    rw [change_old a out,change_old a out]
    exact h.contact _ a
  intro w m
  have eq : owners A (change M x T) w = owners A M w := by
    apply filter_congr
    intro i a
    rw [change_old a out]
  rw [owners,filter_insert]
  by_cases l : w ∈ T
  · rw [if_pos (by rwa [change_self])]
    have room : (owners A M w).card < d.M :=
      lt_of_not_ge fun b => (touch _ l).1 (mem_filter.mpr ⟨m,b⟩)
    exact (card_insert_le _ _).trans (by change (owners A (change M x T) w).card+1 ≤ _; rwa [eq])
  rw [if_neg (by rwa [change_self])]
  change (owners A (change M x T) w).card ≤ _
  rw [eq]
  exact h.load _ m

end
end AHC.Cells
