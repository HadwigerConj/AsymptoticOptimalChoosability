import AsymptoticHadwiger.DemandAtEnd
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

def takeLarge (C : Names) (κ : ℕ → Names) (z : ℝ) (R : ℕ → Prop) :=
  Classes.frequent κ (C.filter R) (z^900)

def discard (C : Names) (κ : ℕ → Names) (z : ℝ) (R : ℕ → Prop) :=
  C.filter R \ takeLarge C κ z R

variable {R R' : ℕ → Prop}

theorem kept (m : x ∈ takeLarge C κ z R) : x ∈ C ∧ R x :=
  mem_filter.mp (Classes.sub m)

theorem subset_kept (sub : ∀ x ∈ C, R x → R' x) :
    takeLarge C κ z R ⊆ takeLarge C κ z R' := by
  have inc : C.filter R ⊆ C.filter R' := by
    intro x m
    obtain ⟨h,t⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨h,sub _ h t⟩
  intro x m
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨inc a,b.trans (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ inc)))⟩

theorem retain (c : x ∈ C) (m : x ∉ discard C κ z R) (e : R x) : x ∈ takeLarge C κ z R :=
  by_contra fun n => m (mem_sdiff.mpr ⟨mem_filter.mpr ⟨c,e⟩,n⟩)

variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem copies (R : ℕ → Prop) : ManyCopies L (takeLarge C κ z R) (z^900) := by
  have ix := r.dom.ix.restrict r.dom.sub
  intro x m
  apply (Classes.many m).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t u
  obtain ⟨b,e⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨b,(ix.same _ (kept m).1 _ (kept b).1 e.symm).2⟩

theorem losses (R : ℕ → Prop) : ((discard C κ z R).card:ℝ) ≤ z^901 := by
  have h := Classes.cost (by positivity : 0 ≤ z^900)
    (show C.filter R ⊆ C from filter_subset _ _) (r.dom.ix.restrict r.dom.sub).count
  rw [← pow_succ'] at h
  exact h

theorem no_left (a : Near p d z L C P f n x) (no : ¬CoversAt L P (f n) x) :
    ¬SharesAt L P (f 0) x := by
  rintro ⟨i,pr,e⟩
  have l := r.path
  have b := (l.line.ends l.eq l.len l.growth l.left l.right).1
  exact b.diff (pr.2 _ b.right.1 (r.below a no _ e)).symm

end Frame
end
end AHC.State.Sample
