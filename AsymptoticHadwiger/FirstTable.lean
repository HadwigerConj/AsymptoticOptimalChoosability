import AsymptoticHadwiger.CountPrescriptions

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {t : ℕ} {X : Names}

theorem SamplingSpace.exception_bound (s : SamplingSpace p U z) :
    z^120 * (p.R * p.ρ) ≤ z^122 := by
  have hz : 0 < z := by linarith only [s.large]
  have h := mul_le_mul s.rank s.rho s.nonneg hz.le
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ z^120)).trans_eq (by ring)

set_option maxRecDepth 4096 in
theorem first_table (s : SamplingSpace p U (scale t))
    (hd : 0 < δ) (hs : δ ≤ 1/100) (ht : 1 < (t:ℝ))
    (vld : Extremal p F U d) (prof : ProfileRules p d (scale t^120) C L)
    (bc : b ∈ C) (classes : ProfilesAt L C X) (P N : Names)
    (count : (pieces.card:ℝ) ≤ ⌈(t:ℝ)^(δ^2/25)⌉₊)
    (small : (X.card:ℝ) ≤ (t:ℝ)^(8*(δ^2/25)))
    (many : (3:ℝ)^⌈7/δ^2⌉₊ * 2 ≤ scale t) :
    ∃ Z, LabelTable d p.q (scale t^120) L C P N Z b pieces ⌈7/δ^2⌉₊ ∧
      (Z.card:ℝ) ≤ scale t^404 := by
  have hz : 0 < scale t := by linarith only [s.large]
  obtain ⟨Z,table,cost⟩ := select_table vld (by positivity : 0 ≤ scale t^120)
    s.nonneg prof bc classes P N pieces ⌈7/δ^2⌉₊
  have le := prescription_count ht count small many
    (n:=281) (by simpa using first_prescription_power hd hs)
  have h := s.nonneg
  have a := mul_le_mul le s.exception_bound (by positivity) (by positivity)
  rw [← pow_add] at a
  exact ⟨Z,table,cost.trans a⟩

set_option maxRecDepth 4096 in
/-- Both endpoints can be chosen outside this single set. -/
theorem joint_exceptions (s : SamplingSpace p U z) (vld : Extremal p F U d)
    (fixed : N ⊆ d.O) (size : (N.card:ℝ) ≤ z)
    (left : (X.card:ℝ) ≤ z^404) (right : (Y.card:ℝ) ≤ z^404) :
    ((X ∪ Y ∪ exceptions d p.q (z^120) N).card:ℝ) ≤ z^410 := by
  have one : 1 ≤ z := by linarith only [s.large]
  have hz := zero_lt_one.trans_le one
  have nr := s.nonneg
  have bound := exceptions_size vld (by positivity : 0 ≤ z^120) fixed
  have a : N.card * (z^120 * (p.R * p.ρ))^2 ≤ z^245 :=
    (mul_le_mul size (pow_le_pow_left₀ (by positivity) s.exception_bound 2)
      (by positivity) hz.le).trans_eq (by ring)
  have c : ((X ∪ Y ∪ exceptions d p.q (z^120) N).card:ℝ) ≤
      (X.card:ℝ) + Y.card + (exceptions d p.q (z^120) N).card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  linarith only [c,bound.trans a,left,right,pow_le_pow_right₀ one (by decide : 245 ≤ 404),
    power_gap s.large (by decide : 404 < 410) (by norm_num : (3:ℝ) ≤ 3000)]

end
end AHC.State.Sample
