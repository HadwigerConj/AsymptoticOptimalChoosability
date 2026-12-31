import AsymptoticHadwiger.ChooseEndGroups
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}
namespace Frame
variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem loss_set (part : Classes.Pieces p d z L (far d C (parity f n 1)) Z pieces)
    (sz : (M.card:ℝ) ≤ z^902) :
    ∃ N, OutsidePieces d C (parity f n 1) N pieces ∧ (N.card:ℝ) ≤ z^994 ∧
      f (n-1) ∉ N ∧ ∀ x ∈ C, x ∉ N → x ∉ P →
      x ∉ M ∧ Sampled d p.q (z^120) (insert x P) := by
  let T := failed d p.q (z^120) P
  let S := ((d.O \ C) ∪ Z) ∪ (M ∪ T)
  let N := S.erase (f (n-1))
  have pen := r.path.penultimate.1
  have keep (x) (o : x ∉ N) (ne : x ≠ f (n-1)) : x ∉ S :=
    fun m => o (mem_erase.mpr ⟨ne,m⟩)
  refine ⟨N,⟨fun R m _ a => (mem_filter.mp (part.sub R m a)).1,
    fun R m _ a => (mem_filter.mp (part.sub R m a)).2,part.apart,?_⟩,?_,notMem_erase _ _,?_⟩
  · intro x u o
    by_cases eq : x = f (n-1)
    · subst x
      exact ⟨r.space.setup.sub (mem_erase.mp (r.path.odd_inside.1 pen)).2,.inl (.inl pen)⟩
    have c : x ∈ C := by_contra fun m =>
      keep x o eq (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨u,m⟩)))
    exact ⟨c,or_iff_not_imp_left.mpr fun k => part.cover _ (mem_filter.mpr ⟨c,k⟩)
      (fun a => keep x o eq (mem_union_left _ (mem_union_right _ a)))⟩
  · obtain ⟨_,_,sp,ext⟩ := r.space.space
    have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show P.card+2 ≤ P.card+3 by omega)).trans r.space.few
    have fail : (T.card:ℝ) ≤ z^400 := sp.failed_le ext r.path.sample few
    have one : 1 ≤ z := by linarith only [sp.large]
    refine le_trans (Nat.cast_le.mpr (show N.card ≤ S.card from card_erase_le)) ?_
    unfold S
    linarith only [union_size ((d.O \ C) ∪ Z) (M ∪ T),union_size (d.O \ C) Z,union_size M T,
      part.small,r.dom.thin,sz,fail,pow_le_pow_right₀ one (by decide : 400 ≤ 993),
      pow_le_pow_right₀ one (by decide : 902 ≤ 993),pow_le_pow_right₀ one (by decide : 991 ≤ 993),
      power_gap sp.large (by decide : 993 < 994) (by norm_num : (5:ℝ) ≤ 3000)]
  intro x c o u
  have no := keep x o (fun eq => u (eq.symm ▸ (mem_erase.mp (r.path.odd_inside.1 pen)).2))
  exact ⟨fun a => no (mem_union_right _ (mem_union_left _ a)),by_contra fun a =>
    no (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨r.space.setup.rules.sub c,a⟩)))⟩

end Frame
end
end AHC.State.Sample
