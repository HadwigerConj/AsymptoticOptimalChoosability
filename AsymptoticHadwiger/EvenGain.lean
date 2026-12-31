import AsymptoticHadwiger.ContactLine
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {l : ℕ}
variable {ι : Type} {G : SimpleGraph ℕ} {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

/-- Delete one end of the path and grow from the label private at
the other end. The even positions that remain outweigh the odd ones. -/
theorem TwoSides.even_gain (s : TwoSides G P A O) (g : Growth G P w hit r)
    (ba : b ∈ A) (j : Joined G (P.erase b)) (ma : v ∈ A) (ne : v ≠ b)
    (mark : Marked hit P v) :
    (∑ t ∈ P, w t) + w b < 2 * ∑ t ∈ A, w t := by
  obtain ⟨i,h,k⟩ := mark
  have ep : A ⊆ P := s.cover ▸ subset_union_left
  have op : O ⊆ P := s.cover ▸ subset_union_right
  have sub : O ⊆ P.erase b :=
    fun _ m => mem_erase.mpr ⟨fun eq => disjoint_left.mp s.disjoint ba (eq ▸ m),op m⟩
  have bound := g.grow _ (erase_subset _ _) j i ⟨v,mem_erase.mpr ⟨ne,ep ma⟩,h⟩ O sub s.odd
    (fun t m e => disjoint_left.mp s.disjoint ma (k _ (op m) e ▸ m))
  rw [sum_erase_eq_sub (f:=w) (ep ba)] at bound
  rw [← s.cover,sum_union s.disjoint] at bound ⊢
  have nn : 0 ≤ ∑ t ∈ O, w t := sum_nonneg (fun _ m => (g.positive _ (op m)).le)
  linarith only [bound,mul_le_mul_of_nonneg_right g.factor.le nn]

theorem TwoSides.join_gain {κ : Type} {hit' : κ → ℕ → Prop} (s : TwoSides G P A O) (g : Growth G P w hit r)
    (ba : b ∈ A) (j : Joined G (P.erase b)) (ma : v ∈ A) (ne : v ≠ b)
    (mark : Marked hit P v)
    (s' : TwoSides G T B W) (h : Growth G T w hit' r)
    (bb : b ∈ B) (j' : Joined G (T.erase b)) (mb : u ∈ B) (ne' : u ≠ b)
    (mark' : Marked hit' T u)
    (dis : Disjoint P (T.erase b))
    (off : ∀ x ∈ P.erase b, ∀ y ∈ T.erase b, ¬G.Adj x y) :
    ∃ I ⊆ P ∪ T, G.IsIndepSet ↑I ∧ (∑ t ∈ P ∪ T, w t) + w b < 2*∑ t ∈ I, w t := by
  have ep : A ⊆ P := s.cover ▸ subset_union_left
  have bt : B ⊆ T := s'.cover ▸ subset_union_left
  have sub := erase_subset_erase b bt
  refine ⟨A ∪ B.erase b,union_subset_union ep (sub.trans (erase_subset _ _)),
    independent_across s.even (s'.even.mono (show ↑(B.erase b) ⊆ (↑B : Set ℕ)
      from erase_subset _ _)) ?_,?_⟩
  · intro x m y n e
    by_cases eq : x = b
    · subst x
      exact s'.even bb (mem_erase.mp n).2 (mem_erase.mp n).1.symm e
    exact off _ (mem_erase.mpr ⟨eq,ep m⟩) _ (sub n) e
  have eq : P ∪ T = P ∪ T.erase b := by
    conv => lhs; rhs; rw [← insert_erase (bt bb)]
    rw [union_insert,insert_eq_of_mem (mem_union_left _ (ep ba))]
  rw [eq,sum_union dis,sum_union (dis.mono ep sub),
    sum_erase_eq_sub (f:=w) (bt bb),sum_erase_eq_sub (f:=w) bb]
  linarith only [s.even_gain g ba j ma ne mark,s'.even_gain h bb j' mb ne' mark']

end
end AHC.State.Sample
