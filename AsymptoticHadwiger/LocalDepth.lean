import AsymptoticHadwiger.LocalPartition

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {r d n : ℕ}
  {v w u : V} {A : Finset (Finset V)} {S T : Finset (ℕ × Finset V)}
  {x y : ℕ × Finset V} {P Q : Finset V}

variable {M k : ℕ} {q : ℝ}

def Covers (F : SimpleGraph V) (r : ℕ) (P : Finset V) (v : V) : Prop :=
  ∀ w, Close F r v w → w ∈ P

structure Sparse (F : SimpleGraph V) (R d M : ℕ) (A : Finset (Finset V)) : Prop where
  short : ∀ P ∈ A, Short F d P
  overlap : ∀ v, (through A v).card ≤ M
  cover : ∀ v, ∃ P ∈ A, Covers F R P v

open scoped Classical in
def core (F : SimpleGraph V) (r : ℕ) (P : Finset V) := P.filter (Covers F r P)

omit [Fintype V] [DecidableEq V] in
theorem mem_core : v ∈ core F r P ↔ Covers F r P v := by
  classical
  rw [core,mem_filter]
  exact ⟨And.right,fun h => ⟨h v self,h⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem shrink (h : ∃ w ∈ core F ((k+1)*r) P, Close F r v w) :
    v ∈ core F (k*r) P := by
  obtain ⟨w,m,a⟩ := h
  apply mem_core.mpr
  intro u b
  have c := a.symm.add b
  rw [add_comm,← Nat.succ_mul] at c
  exact mem_core.mp m u c

def depth (F : SimpleGraph V) (r : ℕ) (A : Finset (Finset V)) (q : ℝ) (v : V) (k : ℕ) :=
  ∑ P ∈ A, q^k * flag (v ∈ core F (k*r) P)

omit [Fintype V] [DecidableEq V] in
theorem depth_nn (F : SimpleGraph V) (r : ℕ) (A : Finset (Finset V)) (v : V)
    (h : 0 ≤ q) (k : ℕ) : 0 ≤ depth F r A q v k :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg h _) (flag_nn _)

omit [Fintype V] in
theorem Sparse.zero (h : Sparse F n d M A) (r : ℕ) (q : ℝ) (v : V) :
    depth F r A q v 0 ≤ M := by
  have l : depth F r A q v 0 ≤ ∑ P ∈ A, (if v ∈ P then (1:ℝ) else 0) := by
    apply sum_le_sum
    intro P _
    rw [pow_zero,one_mul]
    by_cases a : v ∈ core F (0*r) P
    · rw [flag_true a,if_pos (mem_core.mp a _ self)]
    rw [flag_false a]
    split <;> norm_num
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at l
  exact l.trans (by exact_mod_cast h.overlap v)

omit [Fintype V] in
theorem Sparse.deep (h : Sparse F (n*r) d M A) (pos : 0 ≤ q) (v : V) :
    q^n ≤ depth F r A q v n := by
  obtain ⟨P,m,b⟩ := h.cover v
  unfold depth
  refine le_trans ?_ (single_le_sum (f := fun Q => q^n * flag (v ∈ core F (n*r) Q))
    (fun _ _ => mul_nonneg (pow_nonneg pos _) (flag_nn _)) m)
  rw [flag_true (mem_core.mpr b),mul_one]

omit [Fintype V] [DecidableEq V] in
theorem step (h : 0 ≤ q) (F : SimpleGraph V) (r : ℕ) (A : Finset (Finset V))
    (v : V) (k : ℕ) :
    ∑ P ∈ A, q^(k+1) * flag (∃ w ∈ core F ((k+1)*r) P, Close F r v w) ≤
      q * depth F r A q v k := by
  rw [depth,mul_sum]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_assoc,← pow_succ']
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h _)
  by_cases b : ∃ w ∈ core F ((k+1)*r) P, Close F r v w
  · rw [flag_true b,flag_true (shrink b)]
  rw [flag_false b]
  exact flag_nn _

end
end AHC.Local
