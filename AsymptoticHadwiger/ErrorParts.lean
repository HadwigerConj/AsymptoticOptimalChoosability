import AsymptoticHadwiger.ErrorLocalBudget
import AsymptoticHadwiger.ErrorTiming
import AsymptoticHadwiger.ColourPartitions

/-! The second application of Lemma 28, with radius depending on t. -/
namespace AHC.Quantitative
open Real Schedule Local Cells Finset
noncomputable section
open scoped Classical
variable {H K : ℝ} {u : Schedule} {A : u.Timing} {t : ℕ}

theorem colour_parts_size (s : Scales H u) (B : Budget H t)
    (cl : Clock H A) (sk : Size H K 1000) :
    ∃ C : ℝ, Size H C 10000 ∧ ∀ r : ℕ, (r:ℝ) ≤ K*log t →
      ∃ d : ℕ, (d:ℝ) ≤ C*(log t)^2 ∧
        ∀ {V β : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
          HadAtMost G t → Bounded G univ ((t:ℝ)^A.exponent) →
          ∀ n : ℕ, t ≤ n → n ≤ 5*t → ∀ L : V → Finset β, (∀ x, (L x).card = n) →
            ∃ P, GoodParts G L r d t A.ω P := by
  let M := 5100/(A.ω/10)
  have k := sk.pos
  have o := A.pos
  have sm : Size H M 55 := (s.num 5100).div (cl.error.div (s.num 10))
  have m := sm.pos
  have part : ∀ r : ℕ, r ≤ t → AtScale t r M (A.ω/10) :=
    fun _ rt => local_region s B ((cl.error.div (s.num 10)).mono (by decide))
      (by linarith only [A.tiny]) rt
  have budget := local_budget s B 2 (by decide) ((sm.mul sk).mono (by decide))
    (cl.degree.mono (by decide)) ((cl.error.div (s.num 5)).mono (by decide))
  have bound := B.log_gap k zero_lt_one (B.upper (sk.div (s.num 1)))
    (show 1/log (log t) ≤ 1-0 by simpa using B.lower (s.num 1))
  have big := B.log_one
  refine ⟨M*K+2*K,((sm.mul sk).add ((s.num 2).mul sk)).mono (by decide),?_⟩
  intro r hr
  have rt : r ≤ t := by
    rw [rpow_zero,rpow_one,mul_one,one_mul] at bound
    exact_mod_cast hr.trans bound
  obtain ⟨d,l,hd,hl,T⟩ := part r rt
  have rel : M*r*log t ≤ M*K*(log t)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr m.le)
      (log_natCast_nonneg t)]
  have size : (r:ℝ) ≤ K*(log t)^2 := by
    apply hr.trans
    apply mul_le_mul_of_nonneg_left _ k.le
    change 1 ≤ log (t:ℝ) at big
    nlinarith only [big]
  refine ⟨r+d+r,?_,?_⟩
  · push_cast
    linarith only [hd,rel,size]
  intro V β _ _ F minor deg n low upper L cards
  have inc (x : V) : L x ⊆ univ.biUnion L :=
    fun y b => mem_biUnion.mpr ⟨x,mem_univ _,b⟩
  exact colour_parts o (T F minor).some deg (by positivity) inc cards upper
    (budget l (hl.trans rel) n low)

end
end AHC.Quantitative
