import AsymptoticHadwiger.RoundArea
import AsymptoticHadwiger.RoundBounds

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local Cells
open Cells.Prepared
set_option synthInstance.maxSize 512
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {R : V → Finset C} {U W : Finset V} {i : Fin u.L}
variable {j : Fin t} {ψ : ℝ} {k : C × Finset V}

variable [Fintype C] (Q : P.Offers i q U R)

def Detects (bad : V → Action V C t → Prop) :=
  ∀ x z z', (∀ k ∈ P.keys x, z k = z' k) → bad x z = bad x z'

theorem avoid (lo : 1 ≤ L) (hi : L ≤ 11/5) (bd : u.Bounds i t B)
    (D : Lottery Q u.ξ) (bad : V → Action V C t → Prop) (dep : P.Detects bad)
    (rare : ∀ x, prob univ D.law (fun S => bad x (fun k => D.pick k S)) ≤
      exp (-(u.rate i t))) : ∃ z, ∀ x, ¬bad x z := by
  let κ := 2*exp (-(u.rate i t))
  have nn : 0 ≤ κ := by unfold κ; positivity
  have b := bd.pos
  have small : κ < 1 := by
    have one : 1 ≤ 3*t*exp (3*B*(log t)^3) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast bd.big))
        (one_le_exp_iff.mpr (mul_nonneg (by positivity) (pow_nonneg (log_natCast_nonneg _) _)))
    have l : 3*t*exp (3*B*(log t)^3)*κ ≤ 1/2 := bd.cost
    linarith only [l,mul_le_mul_of_nonneg_right one nn]
  let E (x : V) (S : Coins V (C × Finset V) t) := bad x (fun k => D.pick k S)
  let J (x : V) := P.keys x ×ˢ (univ : Finset (Ticket (Tiling.Bits V) t))
  have sp : Sparsity univ D.law E J P.vicinity κ := by
    refine ⟨D.valid,nn,small,fun _ => subset_univ _,?_,?_,?_,?_⟩
    · intro x S T s v e
      apply dep
      intro k m
      exact D.reads k S T s v (fun j a => e _ (Copies.sub m Subset.rfl a))
    · intro x y h
      exact disjoint_left.mpr fun _ m n => disjoint_left.mp (P.far x y h)
        (mem_product.mp m).1 (mem_product.mp n).1
    · exact fun x => (mul_le_mul_of_nonneg_right (P.vicinity_bound lo hi x) nn).trans bd.cost
    exact fun x => (rare x).trans (by unfold κ; linarith)
  obtain ⟨S,_,h⟩ := sp.local_lemma
  exact ⟨fun k => D.pick k S,h⟩

end
end AHC.Schedule.Timing.Input
