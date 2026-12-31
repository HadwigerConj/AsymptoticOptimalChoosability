import AsymptoticHadwiger.ReturnBound
import AsymptoticHadwiger.LightBoundary
namespace AHC.Path
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


/-- An independent set on the return path that beats both tests on D
contradicts fullness on the union. -/
theorem Growth.return_conflict (g : Growth G (D ∪ T) w hit r)
    (jd : Joined G D) (ja : Joined G (D.erase a)) (ad : a ∈ D)
    (ma : Marked hit D a) (split : E ∪ O = D.erase a) (eo : Disjoint E O)
    (ei : G.IsIndepSet ↑E) (oi : G.IsIndepSet ↑O)
    (dis : Disjoint D T) (zt : z ∈ T) (az : G.Adj a z) (be : b ∈ E)
    (label : PrivateAt hit D b i) (only : PrivateAt hit T z i)
    (left : ∀ u ∈ E, ¬G.Adj u z)
    (off : ∀ u ∈ D, u ≠ b → ∀ v ∈ T, v ≠ z → ¬G.Adj u v)
    (full : ∀ I ⊆ D ∪ T, G.IsIndepSet ↑I → 2*(∑ u ∈ I, w u) < ∑ u ∈ D ∪ T, w u)
    (path : T = {z} ∨ Joined G T ∧ (∃ c, Proper G T c) ∧
      ∃ y ∈ T, z ≠ y ∧ Marked hit T y ∧ Joined G (T.erase y)) : False := by
  have e : E ⊆ D.erase a := split ▸ subset_union_left
  have o : O ⊆ D.erase a := split ▸ subset_union_right
  have ba := (mem_erase.mp (e be)).1
  have bd := (mem_erase.mp (e be)).2
  have missA : ¬hit i a := fun h => ba (label.2 a ad h).symm
  have upper (X) (xt : X ⊆ T) (ind : G.IsIndepSet ↑X) :
      let N := X.filter (G.Adj b)
      2*(∑ u ∈ X, w u) - (∑ u ∈ T, w u) < w a + (∑ u ∈ N, w u) ∧
        (∑ u ∈ N, w u) < w a := by
    intro N
    have nz (v) (m : v ∈ N) : v ≠ z := fun eq => left b be (eq ▸ (mem_filter.mp m).2)
    refine g.return_bound jd ja ad ma split eo ei oi dis xt ind (filter_subset _ _) be
      (fun _ m => (mem_filter.mp m).2) ⟨i,label.1,?_⟩ ?_ ?_ full
    · intro u m h
      rcases mem_union.mp m with a|l
      · exact label.2 u (mem_erase.mp a).2 h
      exact (nz u l (only.2 u (xt (mem_filter.mp l).1) h)).elim
    · intro u m v n
      exact off u (mem_erase.mp (o m)).2 (fun eq => disjoint_left.mp eo be (eq ▸ m))
        v (xt (mem_filter.mp n).1) (nz v n)
    intro u m v n edge
    obtain ⟨x,notN⟩ := mem_sdiff.mp n
    by_cases eq : v = z
    · exact left u m (eq ▸ edge)
    exact off u (mem_erase.mp (e m)).2 (fun h => notN (mem_filter.mpr ⟨x,h ▸ edge⟩))
      v (xt x) eq edge
  rcases path with rfl|⟨j,⟨c,col⟩,y,yt,ne,my,del⟩
  · have l := (upper {z} Subset.rfl (by simp [SimpleGraph.IsIndepSet])).1
    have edge := left b be
    simp [sum_filter,edge] at l
    have large := g.heavier (mem_union_left _ ad) (mem_union_right _ zt) az missA only.1
    exact (not_lt_of_ge (lt_mul_of_one_lt_left
      (g.positive _ (mem_union_left _ ad)) g.factor).le) (large.trans (by linarith))
  have s : insert a T ⊆ D ∪ T := insert_subset (mem_union_left _ ad) subset_union_right
  have mark : Marked hit (insert a T) z := ⟨i,only.1,fun u m h =>
    only.2 u ((mem_insert.mp m).resolve_left (fun eq => missA (eq ▸ h))) h⟩
  obtain ⟨X,xt,ind,low⟩ := (g.restrict s).return_gain (disjoint_left.mp dis ad) az.symm
    (fun v m h => by_contra fun n => off a ad ba.symm v m n h.symm)
    j col zt mark yt ne my del
  obtain ⟨b,c⟩ := upper X xt ind
  linarith only [low,b,c]
end
end AHC.Path
