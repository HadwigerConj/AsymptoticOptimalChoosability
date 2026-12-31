import AsymptoticHadwiger.ChoosePatterns
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
namespace Classes

theorem choose_patterns (big : 3000 ≤ z)
    (bound : ((k:ℝ)+1)*(Fintype.card (Shapes.Code (C.image κ) k) * z^600) ≤ z^620) :
    ∃ B : Names, Patterns d (classProfile d κ) C ↑B k ∧ (B.card:ℝ) ≤ z^21 := by
  obtain ⟨B,pat,c⟩ := Shapes.representatives d k (fun _ h => mem_image_of_mem κ (s:=C) h)
  have one : 1 ≤ z := by linarith
  have pos : 0 < z := by linarith
  have num : (Fintype.card (Shapes.Code (C.image κ) k):ℝ) ≤ z^20 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < z^600)
    rw [← pow_add]
    exact (le_mul_of_one_le_left (by positivity) (by linarith : (1:ℝ) ≤ (k:ℝ)+1)).trans bound
  refine ⟨B,pat,(Nat.cast_le.mpr c).trans ?_⟩
  push_cast
  linarith only [num,one_le_pow₀ one (n:=20),
    power_gap big (by decide : 20 < 21) (by norm_num : (2:ℝ) ≤ 3000)]

theorem label_loss (space : SamplingSpace p U z) (ext : Extremal p F U d)
    (act : B ⊆ d.A) (few : (B.card:ℝ) ≤ z^21) :
    ((B.biUnion (exceptional d p.q (z^120))).card:ℝ) ≤ z^143 := by
  have pos : 0 < z := by linarith only [space.large]
  have size (i) (m : i ∈ B) :=
    (exceptional_card ext (by positivity : 0 ≤ z^120) (act m)).trans space.exception_bound
  have b : ((B.biUnion (exceptional d p.q (z^120))).card:ℝ) ≤
      ↑(∑ i ∈ B, (exceptional d p.q (z^120) i).card) := Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at b
  refine (b.trans (sum_le_sum size)).trans ?_
  rw [sum_const,nsmul_eq_mul,show 143 = 21+122 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right few (by positivity)

end Classes
end
end AHC.State.Sample
