import AsymptoticHadwiger.CoinAvoid

namespace AHC.Coin
open Finset
noncomputable section
open scoped Classical
variable {α β γ : Type} [DecidableEq α] {I J K : Finset α} {p : α → ℝ}
  {E D : Finset α → Prop} {f g : Finset α → ℝ}

variable {B C : Finset β} {bad : β → Finset α → Prop} {q : ℝ} {x : β}

/-- Data for the symmetric local lemma of Erdős and Lovász. The bound
q controls the probability of failure given avoidance of other events. -/
structure Sparsity (I : Finset α) (p : α → ℝ) (bad : β → Finset α → Prop)
    (scope : β → Finset α) (near : β → Finset β) (q : ℝ) : Prop where
  valid : Valid I p
  nn : 0 ≤ q
  small : q < 1
  sub : ∀ x, scope x ⊆ I
  reads : ∀ x, Reads I (scope x) (bad x)
  apart : ∀ x y, y ∉ near x → Disjoint (scope x) (scope y)
  size : ∀ x, ((near x).card:ℝ)*q ≤ 1/2
  rare : ∀ x, prob I p (bad x) ≤ q/2

variable {scope : β → Finset α} {near : β → Finset β}
  (h : Sparsity I p bad scope near q)

include h

theorem Sparsity.conditional (B : Finset β) (x : β) :
    prob I p (fun S => bad x S ∧ avoids bad B S) ≤ q * prob I p (avoids bad B) := by
  induction B using Finset.strongInductionOn generalizing x with
  | _ B ih =>
    let C := B \ near x
    have sub : C ⊆ B := sdiff_subset
    have d : Disjoint (scope x) (C.biUnion scope) := by
      apply disjoint_left.mpr
      intro i m n
      obtain ⟨y,w,u⟩ := mem_biUnion.mp n
      exact disjoint_left.mp (h.apart x y (mem_sdiff.mp w).2) m u
    have few : ((B \ C).card:ℝ)*q ≤ 1/2 := by
      apply le_trans _ (h.size x)
      apply mul_le_mul_of_nonneg_right _ h.nn
      apply Nat.cast_le.mpr
      apply card_le_card
      intro y w
      obtain ⟨a,b⟩ := mem_sdiff.mp w
      exact Classical.byContradiction fun e => b (mem_sdiff.mpr ⟨a,e⟩)
    have comp : prob I p (avoids bad C) / 2 ≤ prob I p (avoids bad B) := by
      apply compare_avoid h.valid few
      intro y n
      obtain ⟨a,b⟩ := mem_sdiff.mp n
      exact ih C ⟨sub,fun z => b (z a)⟩ y
    have inc : prob I p (fun S => bad x S ∧ avoids bad B S) ≤
        prob I p (fun S => bad x S ∧ avoids bad C S) :=
      prob_mono h.valid fun _ _ m => ⟨m.1,fun y n => m.2 y (sub n)⟩
    apply inc.trans
    rw [independent p (h.sub x) (h.reads x) (avoids_reads h.reads C) d]
    apply (mul_le_mul_of_nonneg_right (h.rare x) (prob_nn h.valid _)).trans
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left comp h.nn

theorem Sparsity.positive (B : Finset β) : 0 < prob I p (avoids bad B) := by
  induction B using Finset.induction_on with
  | empty => simp [prob,avoids,flag]
  | @insert x B n ih =>
    have bound := h.conditional B x
    have e := h.valid.except (avoids bad B) (fun S => bad x S ∧ avoids bad B S)
    apply lt_of_lt_of_le _ (e.trans (prob_mono h.valid ?_))
    · have t := mul_lt_mul_of_pos_right h.small ih
      linarith only [bound,t]
    intro S _ m y a
    rcases mem_insert.mp a with rfl|a
    · exact fun z => m.2 ⟨z,m.1⟩
    exact m.1 y a

theorem Sparsity.local_lemma [Fintype β] : ∃ S ⊆ I, ∀ x, ¬bad x S := by
  obtain ⟨S,s,m⟩ := prob_witness (h.positive univ)
  exact ⟨S,s,fun x => m x (mem_univ _)⟩

end
end AHC.Coin
