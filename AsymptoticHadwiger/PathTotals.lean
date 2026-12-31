import AsymptoticHadwiger.SecondPositive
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

/-- Path inequalities, in the original units of weight. -/
structure PathTotals (r A B d f : ℝ) : Prop where
  factor : 1 < r
  first : 0 < A
  last : 0 < B
  internal : 0 ≤ d
  odd : 0 ≤ f
  fromFirst : r*(B+d) < A+f
  fromLast : r*(A+d) < B+f
  dropLast : r*f < A+d
  dropFirst : r*f < B+d

theorem TwoSides.totals (s : TwoSides G P A O) (g : Growth G P w hit r)
    (a : v ∈ A) (b : u ∈ A) (ne : v ≠ u)
    (first : Marked hit P v) (last : Marked hit P u)
    (l : Joined G (P.erase v)) (t : Joined G (P.erase u)) :
    PathTotals r (w v) (w u) ((∑ x ∈ A, w x) - w v - w u) (∑ x ∈ O, w x) := by
  have ep : A ⊆ P := s.cover ▸ subset_union_left
  have op : O ⊆ P := s.cover ▸ subset_union_right
  have sum := sum_union (f:=w) s.disjoint
  rw [s.cover] at sum
  have even (x) (m : x ∈ A) (marked : Marked hit P x) :
      (1+r)*((∑ x ∈ A, w x)-w x) < ∑ v ∈ P, w v := by
    obtain ⟨i,h,o⟩ := marked
    rw [← sum_erase_eq_sub m]
    exact g.grow P Subset.rfl s.joined i ⟨x,ep m,h⟩ _
      ((erase_subset _ _).trans ep)
      (s.even.mono (show ↑(A.erase x) ⊆ (↑A : Set ℕ) from erase_subset _ _))
      (fun v u h => (mem_erase.mp u).1 (o _ (ep (mem_erase.mp u).2) h))
  have odd (x) (m : x ∈ A) (j : Joined G (P.erase x)) (y) (n : y ∈ A)
      (d : y ≠ x) (mark : Marked hit P y) :
      (1+r)*(∑ i ∈ O, w i) < (∑ i ∈ P, w i)-w x := by
    obtain ⟨i,h,o⟩ := mark
    rw [← sum_erase_eq_sub (ep m)]
    exact g.grow _ (erase_subset _ _) j i ⟨y,mem_erase.mpr ⟨d,ep n⟩,h⟩ O
      (fun _ e => mem_erase.mpr ⟨fun a => disjoint_left.mp s.disjoint m (a ▸ e),op e⟩)
      s.odd (fun v u h => disjoint_left.mp s.disjoint n (o v (op u) h ▸ u))
  refine ⟨g.factor,g.positive _ (ep a),g.positive _ (ep b),?_,
    sum_nonneg (fun _ h => (g.positive _ (op h)).le),?_,?_,?_,?_⟩
  · rw [← sum_erase_eq_sub a,← sum_erase_eq_sub (mem_erase.mpr ⟨ne.symm,b⟩)]
    exact sum_nonneg fun _ h => (g.positive _ (ep (mem_erase.mp (mem_erase.mp h).2).2)).le
  · linarith only [sum,even v a first]
  · linarith only [sum,even u b last]
  · linarith only [sum,odd u b t v a ne first]
  linarith only [sum,odd v a l u b ne.symm last]

end
end AHC.State.Sample
