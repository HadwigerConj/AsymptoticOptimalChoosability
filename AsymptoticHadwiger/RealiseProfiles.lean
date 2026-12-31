import AsymptoticHadwiger.EndProfiles

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

def copiesOf (L : ℕ → ℕ → Prop) (W : Names) (x : ℕ) :=
  W.filter fun v => ∀ j, L j x ↔ L j v

def ManyCopies (L : ℕ → ℕ → Prop) (W : Names) (a : ℝ) :=
  ∀ x ∈ W, a ≤ ((copiesOf L W x).card:ℝ)

theorem SamplingSpace.another (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (sample : Sampled d p.q (z^120) B) (few : (2:ℝ)^(B.card+2) ≤ z)
    (loss : (Z.card:ℝ) ≤ z^800) (wo : W ⊆ d.O) (large : z^900 ≤ (W.card:ℝ)) :
    ∃ x ∈ W, x ∉ Z ∧ Sampled d p.q (z^120) (insert x B) := by
  have lt : ((failed d p.q (z^120) B).card:ℝ) < (W \ Z).card := by
    have one : 1 ≤ z := by linarith only [space.large]
    have gap := power_gap space.large (by decide : 800 < 900) (by norm_num : (3:ℝ) ≤ 3000)
    linarith only [space.failed_le vld sample few,after_delete W Z,large,loss,gap,
      pow_le_pow_right₀ one (by decide : 400 ≤ 800),one_le_pow₀ one (n:=800)]
  obtain ⟨v,h,f⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp lt)
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  exact ⟨v,m,n,by_contra fun t => f (mem_filter.mpr ⟨wo m,t⟩)⟩

theorem ManyCopies.realise (w : ManyCopies L W (z^900))
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (sample : Sampled d p.q (z^120) B) (few : (2:ℝ)^(B.card+2) ≤ z)
    (loss : (Z.card:ℝ) ≤ z^800) (wo : W ⊆ d.O) (m : x ∈ W) :
    ∃ v ∈ W, (∀ j, L j x ↔ L j v) ∧ v ∉ Z ∧ Sampled d p.q (z^120) (insert v B) := by
  obtain ⟨v,h,n,s⟩ := space.another vld sample few loss
    ((filter_subset _ _).trans wo) (w x m)
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact ⟨v,a,b,n,s⟩

theorem ManyCopies.realise_pair (w : ManyCopies L W (z^900))
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (sample : Sampled d p.q (z^120) B) (few : (2:ℝ)^(B.card+3) ≤ z)
    (wo : W ⊆ d.O) (m : x ∈ W) (l : v ∈ W) :
    ∃ a ∈ W, ∃ b ∈ W, (∀ j, L j x ↔ L j a) ∧ (∀ j, L j v ↔ L j b) ∧
      Sampled d p.q (z^120) (insert a (insert b B)) := by
  have empty : ((∅ : Names).card:ℝ) ≤ z^800 := by simp; positivity
  have bound (j : ℕ) (h : j ≤ B.card+3) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans few
  obtain ⟨b,r,t,_,s⟩ := w.realise space vld sample (bound _ (by omega)) empty wo l
  have h := card_insert_le b B
  obtain ⟨a,k,u,_,e⟩ := w.realise space vld s (bound _ (by omega)) empty wo m
  exact ⟨a,k,b,r,u,t,e⟩

end
end AHC.State.Sample
