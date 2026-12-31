import AsymptoticHadwiger.CellLocal

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local Coin
variable [Fintype V] [DecidableEq V] {d l : ℕ} {δ : ℝ}

namespace Mix
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {p : ι → ℝ}
  {U : Finset (Index ι V)} {g : Finset ι → V → Finset V}
  {w : Rules G d a b δ}

theorem given_region (parts : ∀ S ⊆ I, Separated G 2 d (g S))
    (w : Rules G d a b δ) (p : ι → ℝ) (v : V) (S : Finset ι) (s : S ⊆ I) :
    (1-δ)*flag (g S v).Nonempty ≤ avg (fresh ι V) (chance p w)
      (fun U => flag (v ∈ selected I g w (S.map (left V) ∪ U))) := by
  by_cases h : (g S v).Nonempty
  · rw [flag_true h,mul_one]
    apply (w.keep _ ((parts S s).diam v) v ((parts S s).owner v h)).trans
    let test := fun X => flag (v ∈ w.take (g S v) X)
    change avg univ (chance p w ∘ extra ι (g S v)) test ≤ _
    rw [← avg_pull (included ι h)]
    apply (fresh_valid p w).mono
    intro U t
    simp only [test,mem_selected,pull_left s t,draw,pull_extra,le_refl]
  rw [flag_false h,mul_zero]
  exact (avg_const _ _ 0).symm.le.trans ((fresh_valid p w).mono
    (fun _ _ => flag_nn _))

theorem survival (pv : Valid I p) (parts : ∀ S ⊆ I, Separated G 2 d (g S))
    (w : Rules G d a b δ) (h : δ ≤ 1) (v : V)
    (keep : 1-δ ≤ prob I p (fun S => (g S v).Nonempty)) :
    (1-δ)^2 ≤ prob (I.map (left V) ∪ fresh ι V) (chance p w)
      (fun U => v ∈ selected I g w U) := by
  rw [pow_two]
  apply (mul_le_mul_of_nonneg_left keep (sub_nonneg.mpr h)).trans
  unfold prob
  rw [← avg_mul,avg_union (apart I),avg_map]
  exact pv.mono (given_region parts w p v)

end Mix

end
end AHC.Cells
