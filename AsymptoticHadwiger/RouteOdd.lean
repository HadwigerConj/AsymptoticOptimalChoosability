import AsymptoticHadwiger.RouteSides
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- After deleting z, both odd classes can be designated together. -/
theorem TwoLeaves.route_odd (l : TwoLeaves G D a b x y)
    (g : Growth G (D ∪ (X ∪ Y)) w hit r)
    (dis : Disjoint D (X ∪ Y)) (xy : Disjoint X Y) (zx : z ∈ X)
    (con : Joined G (insert b ((X ∪ Y).erase z)))
    (split : E ∪ O = D) (eo : Disjoint E O) (ae : a ∈ E) (be : b ∈ E)
    (oi : G.IsIndepSet ↑O) (yi : G.IsIndepSet ↑Y)
    (off : ∀ u ∈ O, ∀ v ∈ Y, ¬G.Adj u v)
    (priv : PrivateAt hit D b i) (miss : ∀ v ∈ Y, ¬hit i v) :
    r*((∑ v ∈ O, w v) + ∑ v ∈ Y, w v) <
      (∑ v ∈ E, w v) - w a + (∑ v ∈ X, w v) - w z := by
  have bD := mem_erase.mpr ⟨l.diff.symm,l.right.1⟩
  have j := (l.left.delete l.joined).common con bD (mem_insert_self _ _)
  rw [union_insert,insert_eq_of_mem (mem_union_left _ bD)] at j
  have od : O ⊆ D := split ▸ subset_union_right
  have yz : Y ⊆ (X ∪ Y).erase z := fun v m =>
    mem_erase.mpr ⟨fun eq => disjoint_left.mp xy zx (eq ▸ m),mem_union_right _ m⟩
  have oa : O ⊆ D.erase a := fun v m =>
    mem_erase.mpr ⟨fun eq => disjoint_left.mp eo ae (eq ▸ m),od m⟩
  have h := g.grow _ (union_subset_union (erase_subset a D) (erase_subset z (X ∪ Y))) j i
    ⟨b,mem_union_left _ bD,priv.1⟩ _ (union_subset_union oa yz) (independent_across oi yi off)
    (by
      intro v m seen
      rcases mem_union.mp m with o|t
      · exact disjoint_left.mp eo be ((priv.2 _ (od o) seen) ▸ o)
      exact miss _ t seen)
  rw [sum_union (dis.mono od subset_union_right),
    sum_union (dis.mono (erase_subset _ _) (erase_subset _ _))] at h
  have eq := add_sum_erase D w l.left.1
  rw [← split,sum_union eo,split] at eq
  have eq' := add_sum_erase (X ∪ Y) w (mem_union_left _ zx)
  rw [sum_union xy] at eq'
  linarith only [eq,eq',h]

theorem route_sum {A B Z P E O X Y : ℝ} (hr : 1 < r)
    (pos : 0 ≤ E + O + P + X + Y)
    (one : r*(E-B+P) < O+Z)
    (two : r*(O+Y) < E-A+X-Z)
    (three : r*B+(1+r)*X < A+(P+(X+Y))) : False := by
  linarith only [one,two,three,mul_nonneg (sub_nonneg.mpr hr.le) pos]
end
end AHC.Path
