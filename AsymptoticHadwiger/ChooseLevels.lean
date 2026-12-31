import AsymptoticHadwiger.LevelScales

namespace AHC.Levels
open Finset Filter Real
noncomputable section
open scoped Classical
variable {V ι : Type} {t w k D j : ℕ} {a b d γ ξ C ε : ℝ}
variable [Fintype V] {G : SimpleGraph V} {p : Scales ι} {l : V → ℕ}

abbrev RuleIndex (ι : Type) := Unit ⊕ Unit ⊕ ι ⊕ ι ⊕ ι

namespace Scales.Ready

variable (h : p.Ready t ε) (minor : HadAtMost G t)

theorem positive (h : p.Ready t ε) : 0 < p.base t := lt_of_lt_of_le (by norm_num) h.base

def rules (h : p.Ready t ε) (minor : HadAtMost G t) : RuleIndex ι → Rule V (p.base t)
  | .inl _ => degreeRule (2*p.D+1) h.positive
      (show 0 < p.longDegree t by have := h.ht; unfold longDegree; positivity) minor h.ht
  | .inr (.inl _) =>
      (largeSystem minor h.ht p.small p.cap h.hl zero_le_one).rule 1 h.positive
  | .inr (.inr (.inl i)) => degreeRule (p.w i) h.positive
      (show 0 < p.localDegree t i by have := h.ht; unfold localDegree; positivity) minor h.ht
  | .inr (.inr (.inr (.inl i))) =>
      (largeSystem minor h.ht p.small p.cap h.hl
        (show 0 ≤ p.size t i by unfold size; positivity)).rule (p.h i) h.positive
  | .inr (.inr (.inr (.inr i))) =>
      (recordSystem minor p.small.le (h.count i)).rule (p.h i) h.positive

theorem cost (j : RuleIndex ι) : (h.rules minor j).cost ≤ ε := by
  rcases j with _|(_|(i|(i|i)))
  · exact h.extra
  · exact h.single
  · exact h.degree i
  · exact h.large i
  exact h.stars i

end Scales.Ready

def allowance (ι : Type) [Fintype ι] := 1/(4*((Fintype.card (RuleIndex ι):ℝ)+1))

theorem Scales.Ready.choose [Fintype ι] (h : p.Ready t (allowance ι))
    (minor : HadAtMost G t) :
    ∃ l, ∀ i j, 0 < j → (h.rules minor i).done l j := by
  apply simultaneous _ h.base
  have sum := sum_le_sum (s:=univ) (fun i _ => h.cost minor i)
  rw [sum_const,nsmul_eq_mul,card_univ] at sum
  have low : (p.base t)⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ h.positive (by norm_num)).mpr h.base
  apply lt_of_le_of_lt (add_le_add low sum)
  unfold allowance
  rw [← mul_div_assoc]
  have ub : (Fintype.card (RuleIndex ι):ℝ)*1/(4*((Fintype.card (RuleIndex ι):ℝ)+1)) < 1/4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith
end
end AHC.Levels
