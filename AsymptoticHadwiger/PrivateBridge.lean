import AsymptoticHadwiger.NoThree
import AsymptoticHadwiger.EndReplacement
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


theorem Proper.choose_opposite (p : Proper G S c) (x : ℕ) (k : Bool) :
    ∃ d, Proper G S d ∧ d x ≠ k := by
  by_cases eq : c x = k
  · exact ⟨_,p.flip,by rw [eq]; cases k <;> decide⟩
  exact ⟨_,p,eq⟩

/-- A single edge cannot join two bipartite sets at private vertices
if each side retains a private vertex in the union. -/
theorem Growth.no_bridge (g : Growth G (S ∪ T) w hit r)
    (s : Joined G S) (t : Joined G T)
    (p : Proper G S c) (q : ∃ d, Proper G T d) (dis : Disjoint S T)
    (ax : a ∈ S) (zt : z ∈ T) (edge : G.Adj a z)
    (only : ∀ u ∈ S, ∀ v ∈ T, G.Adj u v → u = a ∧ v = z)
    (left : Marked hit S a) (right : Marked hit T z)
    (xs : x ∈ S) (yt : y ∈ T) (mx : Marked hit (S ∪ T) x) (my : Marked hit (S ∪ T) y) :
    False := by
  obtain ⟨d,k⟩ := q
  obtain ⟨d',col,ne⟩ := k.choose_opposite z (c a)
  have aeq := (g.restrict (show S ⊆ S ∪ T from subset_union_left)).same
    Subset.rfl s p xs ax (mx.mono subset_union_left) left
  have zeq := (g.restrict (show T ⊆ S ∪ T from subset_union_right)).same
    Subset.rfl t col yt zt (my.mono subset_union_right) right
  have both := merge_colours p col dis (by
    intro u h v l e
    obtain ⟨rfl,rfl⟩ := only u h v l e
    exact ne.symm)
  have eq := g.same Subset.rfl (s.union_edge t ax zt edge) both
    (mem_union_left _ xs) (mem_union_right _ yt) mx my
  have ny : y ∉ S := fun b => disjoint_left.mp dis b yt
  simp only [paint,if_pos xs,if_neg ny,aeq,zeq] at eq
  exact ne eq.symm

theorem Growth.no_return (g : Growth G (S ∪ T) w hit r)
    (s : Joined G S) (t : Joined G T) (del : Joined G (S.erase a))
    (p : Proper G S c) (q : ∃ d, Proper G T d) (dis : Disjoint S T)
    (ax : a ∈ S) (zt : z ∈ T) (edge : G.Adj a z)
    (only : ∀ u ∈ S, ∀ v ∈ T, G.Adj u v → v = z)
    (left : Marked hit S a) (right : Marked hit (S.erase a ∪ T) z)
    (xs : x ∈ S.erase a) (yt : y ∈ T) (ne : y ≠ z)
    (mx : Marked hit (S ∪ T) x) (my : Marked hit (S ∪ T) y) : False := by
  have xS := (mem_erase.mp xs).2
  apply g.no_bridge s t p q dis ax zt edge _ left (right.mono subset_union_right) xS yt mx my
  intro u h v l e
  obtain rfl := only u h v l e
  refine ⟨?_,rfl⟩
  by_contra nz
  have sub : S.erase a ∪ T ⊆ S ∪ T := union_subset_union (erase_subset _ _) Subset.rfl
  exact (g.restrict sub).no_three (del.union_edge t (mem_erase.mpr ⟨nz,h⟩) l e)
    (mem_union_left _ xs) (mem_union_right _ yt) (mem_union_right _ l)
    (mx.mono sub) (my.mono sub) right
    (fun eq => disjoint_left.mp dis (eq ▸ xS) yt)
    (fun eq => disjoint_left.mp dis (eq ▸ xS) l) ne
end
end AHC.Path
