import AsymptoticHadwiger.BothArms
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}


def PrivateAt (hit : ι → ℕ → Prop) (D : Finset ℕ) (a : ℕ) (i : ι) :=
  hit i a ∧ ∀ v ∈ D, hit i v → v = a

def CoversAt (hit : ι → ℕ → Prop) (D : Finset ℕ) (a z : ℕ) :=
  ∀ i, PrivateAt hit D a i → hit i z

def SharesAt (hit : ι → ℕ → Prop) (D : Finset ℕ) (a z : ℕ) :=
  ∃ i, PrivateAt hit D a i ∧ hit i z

theorem SharesAt.mark (h : SharesAt hit D a z) :
    Marked hit ((insert z D).erase a) z := by
  obtain ⟨i,⟨_,f⟩,t⟩ := h
  refine ⟨i,t,?_⟩
  intro v m e
  obtain ⟨ne,p⟩ := mem_erase.mp m
  exact (mem_insert.mp p).resolve_right fun k => ne (f _ k e)

theorem mark_of_not_covers (h : ¬CoversAt hit D a z) : Marked hit (insert z D) a := by
  unfold CoversAt at h
  push Not at h
  obtain ⟨i,⟨l,o⟩,n⟩ := h
  refine ⟨i,l,?_⟩
  intro v m t
  exact o _ ((mem_insert.mp m).resolve_left (by rintro rfl; contradiction)) t

/-- First assertion of Lemma 15. The same argument works for any
connected bipartite graph with the given leaves. -/
theorem TwoLeaves.cover_one (l : TwoLeaves G D a b x y)
    (h : Growth G (insert z D) w hit r) (nz : z ∉ D) (p : Proper G D c)
    (touch : ∃ v ∈ D, v ≠ a ∧ v ≠ b ∧ G.Adj v z)
    (sa : SharesAt hit D a z) (sb : SharesAt hit D b z) :
    CoversAt hit D a z ∨ CoversAt hit D b z := by
  by_contra! no
  have ma := mark_of_not_covers no.1
  have mb := mark_of_not_covers no.2
  obtain ⟨T,t,j,u,v,m,k,d,col,e⟩ := l.join_arms h nz ma mb sa.mark sb.mark p touch
  have s : (T.erase a).erase b ⊆ (insert z D).erase a :=
    (erase_subset _ _).trans (erase_subset_erase _ t)
  exact h.after_both t j col u v m ma mb (sa.mark.mono s) e k
end
end AHC.Path
