import AsymptoticHadwiger.RecordTuples
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}

variable [Fintype V]

def absent (A : Finset V) (i : Fin m) (f : V → Fin m) :=
  ∀ v ∈ A, f v ≠ i

theorem absent_bound (i : Fin m) (A : Finset V) :
    ((univ.filter (absent A i)).card:ℝ) ≤
      exp (-(A.card:ℝ)/m) * (univ : Finset (V → Fin m)).card := by
  let allowed (v : V) := if v ∈ A then (univ : Finset (Fin m)).erase i else univ
  have eq : univ.filter (absent A i) = Fintype.piFinset allowed := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,absent]
    constructor
    · intro h v
      unfold allowed
      split
      · exact mem_erase.mpr ⟨h v (by assumption),mem_univ _⟩
      exact mem_univ _
    intro h v hv
    have q := h v
    rw [show allowed v = univ.erase i by simp [allowed,hv]] at q
    exact (mem_erase.mp q).1
  have total : (univ : Finset (V → Fin m)).card = ∏ _v : V, m := by
    simp
  rw [eq,Fintype.card_piFinset,total,Nat.cast_prod,Nat.cast_prod]
  have pm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have er : ((univ.erase i).card:ℝ) ≤ exp (-1/(m:ℝ)) * m := by
    have size : (univ.erase i).card + 1 = m := by
      simpa using card_erase_add_one (mem_univ i)
    have eq' : ((univ.erase i).card:ℝ) + 1 = m := by exact_mod_cast size
    have d := mul_le_mul_of_nonneg_right (add_one_le_exp (-1/(m:ℝ))) (Nat.cast_nonneg m)
    rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at d
    linarith only [d,eq']
  have ex : exp (-(A.card:ℝ)/m) =
      ∏ v : V, (if v ∈ A then exp (-1/(m:ℝ)) else 1) := by
    rw [← prod_filter,show univ.filter (fun v => v ∈ A) = A by ext; simp,
      prod_const,← exp_nat_mul]
    congr 1
    ring
  rw [ex,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro v _
  by_cases h : v ∈ A
  · simpa only [allowed,if_pos h] using er
  simp [allowed,h]

theorem few_absent (I : Finset ι) (pool : ι → Finset V) (want : ι → Fin m)
    (pos : 0 < m) (size : ∀ i ∈ I, s ≤ (pool i).card) :
    ∃ f : V → Fin m, ((I.filter fun i => absent (pool i) (want i) f).card:ℝ)
      ≤ I.card * exp (-(s:ℝ)/m) := by
  letI : NeZero m := ⟨pos.ne'⟩
  let F := (univ : Finset (V → Fin m))
  let R (f : V → Fin m) (i : ι) := absent (pool i) (want i) f
  have upper : ∑ f ∈ F, (Records.count I (R f):ℝ) ≤
      ∑ _f ∈ F, (I.card:ℝ) * exp (-(s:ℝ)/m) := by
    rw [Records.double,sum_const,nsmul_eq_mul]
    calc
      _ ≤ ∑ _i ∈ I, exp (-(s:ℝ)/m) * F.card := by
        apply sum_le_sum
        intro i hi
        apply (absent_bound (want i) (pool i)).trans
        gcongr
        exact size i hi
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  by_contra! fail
  exact (not_lt.mpr upper) (sum_lt_sum_of_nonempty univ_nonempty (fun f _ => fail f))
end
end AHC.Levels
