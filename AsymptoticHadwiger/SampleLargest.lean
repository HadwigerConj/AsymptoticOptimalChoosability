import AsymptoticHadwiger.AttachLargest

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}


theorem ManyCopies.pick (w : ManyCopies L W (z^900)) (m : x ∈ W)
    (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (sample : Sampled d p.q (z^120) B) (few : (2:ℝ)^B.card ≤ z)
    (loss : (Z.card:ℝ) ≤ z^800) (wc : W ⊆ C) (co : C ⊆ d.O) :
    ∃ v ∈ W, (∀ j, L j x ↔ L j v) ∧ v ∉ Z ∧ Additional p d (z^120) C B v := by
  obtain ⟨v,h,n,s⟩ := space.additional vld sample few
    ((filter_subset _ _).trans wc) co (w x m) loss
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact ⟨v,a,b,n,s⟩

structure ExtensionBy (p : Params) (d : Data) (z : ℝ) (C Z P B : Names) (k : ℕ) : Prop where
  sub : P ⊆ B
  extra : B ⊆ P ∪ (C \ Z)
  sample : Sampled d p.q (z^120) B
  card : B.card ≤ P.card + k

theorem ExtensionBy.refl (m : Sampled d p.q (z^120) P) :
    ExtensionBy p d z C Z P P 0 :=
  ⟨Subset.rfl,subset_union_left,m,le_rfl⟩

theorem ExtensionBy.add (e : ExtensionBy p d z C Z P B k)
    (l : Additional p d (z^120) C B v) (good : v ∉ Z) :
    ExtensionBy p d z C Z P (insert v B) (k+1) :=
  ⟨e.sub.trans (subset_insert _ _),
    insert_subset (mem_union_right _ (mem_sdiff.mpr ⟨l.inside,good⟩)) e.extra,l.sample,
    (card_insert_le _ _).trans (Nat.add_le_add_right e.card 1)⟩

theorem EndSpace.largest_left (s : EndSpace p d z δ L C P J k f n)
    (a : LeftFamily p d (z^120) L P A f n) (ac : A ⊆ C)
    (many : ManyCopies L A (z^900)) (loss : (Z.card:ℝ) ≤ z^800)
    (e : ExtensionBy p d z C Z P B 1) :
    ∃ b R, ExtensionBy p d z C Z P R 2 ∧ B ⊆ R ∧
      (A.Nonempty → b ∈ A ∩ R ∧ ∀ v ∈ A, profileLe L v b) := by
  by_cases ne : A.Nonempty
  · obtain ⟨w,m,top⟩ := largest_profile ne a.chain
    obtain ⟨F,U,space,vld⟩ := s.space
    have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (e.card.trans (show P.card + 1 ≤ P.card + 3 by omega))).trans s.few
    obtain ⟨b,r,eq,g,l⟩ := many.pick m space vld e.sample few loss ac s.setup.rules.sub
    exact ⟨b,_,e.add l g,subset_insert _ _,fun _ =>
      ⟨mem_inter.mpr ⟨r,mem_insert_self _ _⟩,fun v h j k => (eq j).mp (top _ h _ k)⟩⟩
  exact ⟨0,B,⟨e.sub,e.extra,e.sample,e.card.trans (by omega)⟩,Subset.rfl,
    fun m => (ne m).elim⟩

end
end AHC.State.Sample
