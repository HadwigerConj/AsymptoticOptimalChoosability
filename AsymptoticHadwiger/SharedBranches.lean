import AsymptoticHadwiger.BranchFamilies
import AsymptoticHadwiger.MeetPairs

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

def shared (G : SimpleGraph V) (P : V → Set V) (A : Finset V) (x y : V) :=
  A.filter fun a => Link G P a x ∧ Link G P a y

/-- If every pair of roots has sufficiently many common neighbours
then each neighbour can be assigned to at most one root so that the
resulting disjoint stars form a complete minor. -/
theorem Family.complete [Fintype V] (h : Family G U P)
    (sa : A ⊆ U) (sb : B ⊆ U) (off : Disjoint A B)
    (r : Fin m → V) (mem : ∀ i, r i ∈ B) (inj : Function.Injective r)
    (many : ∀ i j, quota m ≤ (shared G P A (r i) (r j)).card) (pos : 0 < m) :
    Nonempty (Model G m) := by
  obtain ⟨f,meet⟩ := meet_pairs pos (fun i j => shared G P A (r i) (r j)) many
  let L (i : Fin m) := A.filter fun x => f x = i ∧ Link G P x (r i)
  let S (i : Fin m) := insert (r i) (L i)
  have sub (i) : S i ⊆ U :=
    insert_subset (sb (mem i)) ((filter_subset _ _).trans sa)
  have apart (i) (x : V) (a : x ∈ A) : x ≠ r i :=
    fun eq => disjoint_left.mp off a (eq.symm ▸ mem i)
  refine ⟨⟨fun i => bundle P (S i),?_,?_,?_⟩⟩
  · intro i
    apply h.star (sub i) (mem_insert_self _ _)
    intro y n ne
    exact (mem_filter.mp ((mem_insert.mp n).resolve_left ne)).2.2.symm
  · intro i j ne
    apply h.disjoint (sub i) (sub j)
    apply disjoint_left.mpr
    intro v u w
    rcases mem_insert.mp u with e|a <;> rcases mem_insert.mp w with d|b
    · exact ne (inj (e.symm.trans d))
    · exact apart i _ (mem_filter.mp b).1 e
    · exact apart j _ (mem_filter.mp a).1 d
    exact ne ((mem_filter.mp a).2.1.symm.trans (mem_filter.mp b).2.1)
  intro i j _
  obtain ⟨v,n,eq⟩ := meet i j
  obtain ⟨a,one,two⟩ := mem_filter.mp n
  have vi : v ∈ S i := mem_insert_of_mem (mem_filter.mpr ⟨a,eq,one⟩)
  obtain ⟨x,u,y,w,e⟩ := two
  exact ⟨x,bundled P vi u,y,bundled P (mem_insert_self _ _) w,e⟩

theorem Family.few_shared [Fintype V] (h : Family G U P) (minor : HadAtMost G t)
    (ht : 0 < t) (sa : A ⊆ U) (sx : X ⊆ U) (off : Disjoint A X) (big : t < X.card) :
    ∃ b ∈ X, ∃ c ∈ X, b ≠ c ∧ (shared G P A b c).card < quota (t+1) := by
  by_contra! full
  obtain ⟨B,sub,eq⟩ := exists_subset_card_eq (show t+1 ≤ X.card from big)
  let r := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans eq)).symm
  have mem (i) := sub (r i).property
  have inj : Function.Injective (fun i => (r i).val) := Subtype.val_injective.comp r.injective
  have many (i j) : quota (t+1) ≤ (shared G P A (r i) (r j)).card := by
    by_cases e : i = j
    · subst j
      letI : Nontrivial (Fin (t+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨l,ne⟩ := exists_ne i
      apply (full _ (mem i) _ (mem l) (inj.ne ne.symm)).trans
      apply card_le_card
      intro v m
      obtain ⟨a,w,_⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨a,w,w⟩
    exact full _ (mem i) _ (mem j) (inj.ne e)
  obtain ⟨M⟩ := h.complete sa sx off _ mem inj many (Nat.succ_pos _)
  exact Nat.not_succ_le_self t (minor _ M)
end
end AHC.Levels
