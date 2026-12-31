import AsymptoticHadwiger.NeighbourBlocks

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}

/-- Colour the vertices so that at most a quarter of the block
and colour pairs have no representative. -/
theorem block_map [Fintype V] (U : Finset V) (L : V → Fin n → Finset V)
    (pos : 0 < m) (size : ∀ x ∈ U, ∀ i, (L x i).card = 3*m) :
    ∃ f : V → Fin m, 4 * (∑ j : Fin m, ∑ x ∈ U, missed (L x) f j) ≤ m*U.card*n := by
  let I := (univ : Finset (Fin m)) ×ˢ (U ×ˢ (univ : Finset (Fin n)))
  obtain ⟨f,h⟩ := few_absent I (fun e => L e.2.1 e.2.2) Prod.fst pos (s:=3*m)
    (fun e m => (size e.2.1 (mem_product.mp (mem_product.mp m).2).1 _).ge)
  let bad := I.filter fun e => absent (L e.2.1 e.2.2) e.1 f
  have eq : bad.card = ∑ j : Fin m, ∑ x ∈ U, missed (L x) f j := by
    unfold bad I missed
    apply Nat.cast_injective (R:=ℝ)
    simp only [Nat.cast_sum,← sum_boole,sum_product]
  have total : I.card = m*U.card*n := by simp [I,mul_assoc]
  refine ⟨f,?_⟩
  rw [← eq,← total]
  have e : exp (-((3*m:ℕ):ℝ)/m) ≤ 1/4 := by
    have eq' : -((3*m:ℕ):ℝ)/m = -3 := by push_cast; field_simp
    rw [eq',exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ) < 4)).mpr (by linarith only [add_one_le_exp 3])
  have a : (bad.card:ℝ) ≤ I.card * ((1:ℝ)/4) := h.trans (by gcongr)
  exact_mod_cast (show (4:ℝ)*bad.card ≤ I.card by linarith only [a])
end
end AHC.Levels
