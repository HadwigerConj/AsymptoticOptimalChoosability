import AsymptoticHadwiger.AttachmentEnds

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}


theorem SamplingSpace.additional (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (s : Sampled d p.q (z^120) B) (few : (2:ℝ)^B.card ≤ z)
    (wc : W ⊆ C) (co : C ⊆ d.O) (large : z^900 ≤ (W.card:ℝ))
    (loss : (Z.card:ℝ) ≤ z^800) :
    ∃ v ∈ W, v ∉ Z ∧ Additional p d (z^120) C B v := by
  have one : 1 < z := by linarith only [space.large]
  have a := choices space.large vld (by positivity : 0 ≤ z^120) le_rfl space.nonneg
    space.rho space.rank (le_refl 1) (by decide : 1 + 246 ≤ 400)
  have sm : (B.card:ℝ) < 2^B.card := by exact_mod_cast Nat.lt_two_pow_self (n := B.card)
  have sz : B.card ≤ ⌊z^1⌋₊ := Nat.le_floor (by rw [pow_one]; exact sm.le.trans few)
  have r := s.start few zero_le_one
  have lt : ((avoid d p.q (z^120) 1 B).card:ℝ) < (W \ Z).card := by
    linarith only [a.bound B r sz,after_delete W Z,large,loss,
      power_gap space.large (by decide : 800 < 900) (by norm_num : (3:ℝ) ≤ 3000),
      pow_le_pow_right₀ one.le (by decide : 400 ≤ 800),one_le_pow₀ one.le (n:=800)]
  obtain ⟨v,h,f⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp lt)
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  exact ⟨v,m,n,wc m,fresh f,(r.add a.nq a.ny le_rfl (co (wc m)) f).toSampled,
    fun l => f (mem_union_left _ (mem_union_right _ l))⟩

/-- Neighbours in the same class provide mates even after the
deletions used in choosing a minimum path. -/
def MateSupply (p : Params) (d : Data) (L : ℕ → ℕ → Prop) (C : Names) (z : ℝ) :=
  ∀ a ∈ C, ∃ W ⊆ C, z^900 ≤ (W.card:ℝ) ∧ ∀ v ∈ W, d.G.Adj a v ∧
    rounded p d v = rounded p d a ∧ profileLe L a v

theorem EndSpace.mates (s : EndSpace p d z δ L C P J k f n)
    (supply : MateSupply p d L C z)
    (a : i ∈ P) (b : j ∈ P) (sample : Sampled d p.q (z^120) (insert x P)) :
    ∃ v u, EndMates p d (z^120) L C P i j x v u := by
  obtain ⟨F,U,space,vld⟩ := s.space
  obtain ⟨X,c,l,m⟩ := supply _ (s.setup.sub a)
  obtain ⟨Y,e,k,h⟩ := supply _ (s.setup.sub b)
  have empty : ((∅ : Names).card:ℝ) ≤ z^800 := by simp; positivity
  have bound (j : ℕ) (h : j ≤ P.card+3) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans s.few
  have r := card_insert_le x P
  obtain ⟨v,w,_,left⟩ := space.additional vld sample (bound _ (by omega)) c s.setup.rules.sub l empty
  have t := card_insert_le v (insert x P)
  obtain ⟨u,q,_,right⟩ := space.additional vld left.sample (bound _ (by omega)) e
    s.setup.rules.sub k empty
  exact ⟨v,u,left,right,(m _ w).1,(h _ q).1,(m _ w).2.1,(h _ q).2.1,
    (m _ w).2.2,(h _ q).2.2⟩

end
end AHC.State.Sample
