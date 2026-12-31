import AsymptoticHadwiger.MissingPair
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {j k : ι} {p : ℕ}

/-- Replacing the leaf b by p leaves a connected bipartite graph
whose other end a can still be deleted. -/
theorem TwoLeaves.replace_end (l : TwoLeaves G D a b x y)
    (col : Proper G D c) (out : p ∉ D)
    (attach : ∀ v ∈ D.erase b, G.Adj v p ↔ v = y) :
    let S := insert p (D.erase b)
    Joined G S ∧ Joined G (S.erase a) ∧ ∃ d, Proper G S d := by
  intro S
  have j := l.right.delete l.joined
  have m := mem_erase.mpr ⟨l.right.2.2.1.ne.symm,l.right.2.1⟩
  have e := (attach _ m).mpr rfl
  refine ⟨j.add m e,?_,?_⟩
  · have leaf := l.left.shrink (erase_subset _ _) j (mem_erase.mpr ⟨l.diff,l.left.1⟩)
      m l.other.symm
    have ne : a ≠ p := by rintro rfl; exact out l.left.1
    unfold S
    rw [erase_insert_of_ne ne.symm]
    exact (leaf.delete j).add (mem_erase.mpr ⟨l.other,m⟩) e
  have outside : p ∉ D.erase b := fun m => out (mem_erase.mp m).2
  refine ⟨_,(col.mono (erase_subset _ _)).insert outside (k:=!(c y)) ?_⟩
  intro u h e
  rw [(attach u h).mp e]
  cases c y <;> decide

theorem PrivateAt.off_end (q : PrivateAt hit D b i) (miss : ¬hit i p) :
    ∀ u ∈ insert p (D.erase b), ¬hit i u := by
  intro u m e
  obtain ⟨ne,d⟩ := mem_erase.mp ((mem_insert.mp m).resolve_left (fun r => miss (r ▸ e)))
  exact ne (q.2 _ d e)

/-- Lemma 16(iii) from the missing labels in (i) and (ii). -/
theorem TwoLeaves.route_miss (l : TwoLeaves G D a b x y)
    (col : Proper G D c) (out : p ∉ D)
    (attach : ∀ v ∈ D.erase b, G.Adj v p ↔ v = y)
    (g : Growth G (insert p (D.erase b) ∪ insert z T) w hit r)
    (t : Joined G (insert z T)) (az : G.Adj a z)
    (dis : Disjoint (insert p (D.erase b)) (insert z T))
    (off : ∀ u ∈ insert p (D.erase b), ∀ v ∈ T, ¬G.Adj u v)
    (start : PrivateAt hit D a i) (endHit : hit i z)
    (avoid : ∀ v ∈ T, ¬hit i v) (noP : ¬hit i p)
    (first : PrivateAt hit D b j) (miss : ∀ v ∈ insert z T, ¬hit j v)
    (second : PrivateAt hit D b k) (no : ¬hit k z) (np : ¬hit k p) :
    ∃ u, PrivateAt hit D b u ∧ ¬hit u p ∧ ∀ v ∈ T, ¬hit u v := by
  by_cases seen : hit j p
  · obtain ⟨s,d,_,q⟩ := l.replace_end col out attach
    have ne : p ≠ a := by rintro rfl; exact out l.left.1
    refine ⟨k,second,np,g.miss_other s q d t az
      (mem_insert_of_mem (mem_erase.mpr ⟨l.diff,l.left.1⟩))
      (mem_erase.mpr ⟨ne,mem_insert_self _ _⟩) dis off
      ⟨start.1,?_⟩ endHit avoid ⟨seen,?_⟩ miss (second.off_end np) no⟩
    · intro u m e
      exact start.2 _ (mem_erase.mp ((mem_insert.mp m).resolve_left
        (fun r => noP (r ▸ e)))).2 e
    intro u m e
    exact (mem_insert.mp m).resolve_right fun b =>
      (mem_erase.mp b).1 (first.2 _ (mem_erase.mp b).2 e)
  exact ⟨j,first,seen,fun v h => miss v (mem_insert_of_mem h)⟩
end
end AHC.Path
