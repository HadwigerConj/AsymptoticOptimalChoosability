import AsymptoticHadwiger.EndPairTest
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

theorem common (w : PartialProfiles d z L C P W f n) :
    ∃ j ∈ B, PrivateAt L P (f n) j ∧ ∀ v ∈ W, ¬L j v := by
  have e := r.space.setup
  have bn := r.path.line.inside n le_rfl
  by_cases ne : W.Nonempty
  · obtain ⟨u,m,top⟩ := w.maximal r.space ne
    have miss := w.partialEnd u m
    unfold CoversAt at miss
    push Not at miss
    obtain ⟨i,pr,no⟩ := miss
    have lab := e.rules.active _ (e.sub bn) i pr.1
    obtain ⟨j,patt⟩ := e.pat.copy _ (insert_subset (w.sub m) e.sub)
      ((card_insert_le u P).trans e.small) i lab
    have priv : PrivateAt L P (f n) j.val :=
      ⟨(patt _ (mem_insert_of_mem bn)).mpr pr.1,
        fun v h l => pr.2 _ h ((patt _ (mem_insert_of_mem h)).mp l)⟩
    refine ⟨_,j.property,priv,?_⟩
    intro v h l
    have a : j.val ∈ endProfile L P (f n) v := ⟨priv,l⟩
    exact no ((patt _ (mem_insert_self _ _)).mp (top _ h a).2)
  obtain ⟨j,h,l⟩ := e.pat.private_copy e.sub bn
    ((Nat.le_add_right _ _).trans e.small) r.path.right
  exact ⟨_,j.property,⟨h,l⟩,fun v m => (ne ⟨v,m⟩).elim⟩

theorem short_even :
    2 * (∑ u ∈ parity f n 0, rounded p d u) <
      (∑ u ∈ P, rounded p d u) + 2 * rounded p d (f 0) := by
  have a := r.path
  have s := parity_sides a.line a.eq
  have ep : parity f n 0 ⊆ P := s.cover ▸ subset_union_left
  have m : f 0 ∈ parity f n 0 := in_parity.mpr ⟨0,Nat.zero_le _,rfl,rfl⟩
  have sub := erase_subset (f 0) (parity f n 0)
  have bound := a.growth.half Subset.rfl s.joined a.left (ep m) (sub.trans ep)
    (s.even.mono (show (↑((parity f n 0).erase (f 0)) : Set ℕ) ⊆ ↑(parity f n 0) from sub))
    (notMem_erase _ _)
  linarith only [bound,add_sum_erase _ (rounded p d) m]

end Frame
end
end AHC.State.Sample
