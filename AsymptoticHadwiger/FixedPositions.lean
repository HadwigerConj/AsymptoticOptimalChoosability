import AsymptoticHadwiger.AdjustBothEnds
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

theorem profiles :
    ∃ X, ProfilesAt L C X ∧ (X.card:ℝ) ≤ (p.t:ℝ)^(8*(δ^2/25)) := by
  let R := C.image κ
  have ex (b : Names) : ∃ x, b ∈ R → x ∈ C ∧ κ x = b := by
    by_cases m : b ∈ R
    · obtain ⟨x,u,e⟩ := mem_image.mp m
      exact ⟨x,fun _ => ⟨u,e⟩⟩
    exact ⟨0,fun h => (m h).elim⟩
  choose g h using ex
  have size : (R.image g).card ≤ (D.image κ).card :=
    card_image_le.trans (card_le_card (image_subset_image r.dom.sub))
  refine ⟨R.image g,?_,(Nat.cast_le.mpr size).trans r.count⟩
  intro x m
  have b : κ x ∈ R := mem_image_of_mem _ m
  obtain ⟨c,e⟩ := h _ b
  exact ⟨g (κ x),mem_image_of_mem _ b,
    ((r.dom.ix.restrict r.dom.sub).same x m _ c e.symm).2⟩

omit r in
def held (d : Data) (z : ℝ) (C : Names) (κ : ℕ → Names) (P : Names) (f : ℕ → ℕ) (n : ℕ) :=
  P.filter fun x => (x ≠ f 0 ∧ x ≠ f n) ∨ fixed d z C κ (parity f n 1) x

omit r in
theorem held_or_out (m : u ∈ P)
    (a : adjusted d z C κ (parity f n 1) Z u v) :
    v ∈ held d z C κ P f n ∨ v ∉ Z := by
  rcases a with ⟨b,rfl⟩|⟨_,e⟩
  · exact .inl (mem_filter.mpr ⟨m,.inr b⟩)
  exact .inr e

theorem size_held : ((held d z C κ P f n).card:ℝ) ≤ z := by
  have t : (P.card:ℝ) ≤ 2^P.card :=
    by exact_mod_cast (Nat.lt_two_pow_self (n:=P.card)).le
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (t.trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right _ _)).trans r.space.few))

theorem safe_held (o : parity g n 1 = parity f n 1)
    (a : adjusted d z C κ (parity f n 1) Z (f 0) (g 0))
    (b : adjusted d z C κ (parity f n 1) Z (f n) (g n))
    (u : ∀ v ∈ T, v = g 0 ∨ v = g n ∨ v ∈ (P.erase (f 0)).erase (f n)) :
    Disjoint (T \ held d z C κ P f n) Z ∧
    ∀ v ∈ ({g 0,g n} : Names), v ∈ Z → fixed d z C κ (parity g n 1) v := by
  constructor
  · apply disjoint_left.mpr
    intro v m e
    obtain ⟨w,h⟩ := mem_sdiff.mp m
    apply h
    rcases u v w with rfl|rfl|w
    · exact (held_or_out (r.path.line.inside 0 (Nat.zero_le _)) a).resolve_right (not_not.mpr e)
    · exact (held_or_out (r.path.line.inside n le_rfl) b).resolve_right (not_not.mpr e)
    obtain ⟨ne,q⟩ := mem_erase.mp w
    obtain ⟨p,m⟩ := mem_erase.mp q
    exact mem_filter.mpr ⟨m,.inl ⟨p,ne⟩⟩
  rw [o]
  intro v m e
  have aux (x y) (j : adjusted d z C κ (parity f n 1) Z x y) (k : y ∈ Z) :
      fixed d z C κ (parity f n 1) y := by
    rcases j with ⟨q,rfl⟩|⟨_,n⟩
    · exact q
    exact (n k).elim
  rcases mem_insert.mp m with rfl|m
  · exact aux _ _ a e
  obtain rfl := mem_singleton.mp m
  exact aux _ _ b e

end Frame
end
end AHC.State.Sample
