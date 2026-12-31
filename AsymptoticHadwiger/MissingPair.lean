import AsymptoticHadwiger.PrivateBridge
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {j k : ι}

/-- The third assertion of Lemma 16 uses only the first two missing
labels and a connected set on the other side of z. -/
theorem Growth.miss_other (g : Growth G (S ∪ insert z T) w hit r)
    (s : Joined G S) (p : Proper G S c) (del : Joined G (S.erase a))
    (t : Joined G (insert z T)) (az : G.Adj a z) (as : a ∈ S)
    (xs : x ∈ S.erase a) (dis : Disjoint S (insert z T))
    (off : ∀ u ∈ S, ∀ v ∈ T, ¬G.Adj u v)
    (start : PrivateAt hit S a i) (endHit : hit i z) (avoid : ∀ v ∈ T, ¬hit i v)
    (first : PrivateAt hit S x j) (miss : ∀ v ∈ insert z T, ¬hit j v)
    (second : ∀ u ∈ S, ¬hit k u) (no : ¬hit k z) :
    ∀ v ∈ T, ¬hit k v := by
  intro v vm see
  obtain ⟨R,sub,jr,zr,col,y,yr,yk,one⟩ :=
    t.first (mem_insert_self _ _) (P := hit k) ⟨v,mem_insert_of_mem vm,see⟩
  have aR : Marked hit (S.erase a ∪ R) z := by
    refine ⟨i,endHit,?_⟩
    intro u h e
    rcases mem_union.mp h with l|m
    · exact ((mem_erase.mp l).1 (start.2 u (mem_erase.mp l).2 e)).elim
    exact (mem_insert.mp (sub m)).resolve_right fun b => avoid u b e
  have bR : Marked hit (S ∪ R) x := by
    refine ⟨j,first.1,?_⟩
    intro u h e
    exact first.2 u ((mem_union.mp h).resolve_right fun m => miss u (sub m) e) e
  have cR : Marked hit (S ∪ R) y :=
    ⟨k,yk,fun u h e => one u ((mem_union.mp h).resolve_left fun m => second u m e) e⟩
  refine (g.restrict (union_subset_union Subset.rfl sub)).no_return s jr del p col
    (dis.mono_right sub) as zr az ?_ ⟨i,start⟩ aR xs yr (fun e => no (e ▸ yk)) bR cR
  intro u h v m e
  exact (mem_insert.mp (sub m)).resolve_right fun l => off u h v l e
end
end AHC.Path
