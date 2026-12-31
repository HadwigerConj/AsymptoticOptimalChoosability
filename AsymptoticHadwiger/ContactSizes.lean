import AsymptoticHadwiger.PairMate
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ContactData
variable (a : ContactData p d z δ L C P W J k f n x i h q u l)
  (r : ReturnLine p d L J W T (f n) u i g m)
include a r

theorem capacity (hs : δ ≤ 1/100) :
    (insert x P ∪ T.erase (f n)).card + 4 + ⌈1+1/((p.L-1)-1)⌉₊ ≤ ⌈6/δ⌉₊ := by
  have e := a.comp.setup
  have pos := e.pos
  have path := e.first
  have b := (path.line.number path.growth path.len path.left path.right).length_bound
  have c := (r.path.number r.gr r.len r.left r.right).length_bound
  change (n:ℝ)+1 < (1+(1+δ))/((1+δ)-1) at b
  change (m:ℝ)+1 < (1+(p.L-1))/((p.L-1)-1) at c
  rw [e.rate] at c ⊢
  rw [show (1:ℝ)+δ-1 = δ by ring] at b c ⊢
  have ps : P.card ≤ n+1 := by
    rw [← path.eq,vertices]
    exact card_image_le.trans (le_of_eq (card_range _))
  have ts : T.card ≤ m+1 := by
    rw [← r.eq,vertices]
    exact card_image_le.trans (le_of_eq (card_range _))
  have le := (card_union_le (insert x P) (T.erase (f n))).trans
    (Nat.add_le_add ((card_insert_le _ _).trans (Nat.add_le_add_right ps 1))
      ((card_le_card (erase_subset _ _)).trans ts))
  have z := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1+1/δ)
  have v : (1:ℝ)+1/δ+1 = (2*δ+1)/δ := by field_simp; ring
  rw [v,lt_div_iff₀ pos] at z
  rw [lt_div_iff₀ pos] at b c
  refine (Nat.add_le_add_right (Nat.add_le_add_right le 4) _).trans
    (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil (6/δ))))
  push_cast
  rw [le_div_iff₀ pos]
  linarith only [b,c,z,hs]

end ContactData
end
end AHC.State.Sample
