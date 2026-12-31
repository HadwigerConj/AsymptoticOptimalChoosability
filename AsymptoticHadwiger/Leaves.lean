import AsymptoticHadwiger.Components
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}


def LeafAt (G : SimpleGraph ℕ) (D : Finset ℕ) (a x : ℕ) :=
  a ∈ D ∧ x ∈ D ∧ G.Adj a x ∧ ∀ y ∈ D, G.Adj a y → y = x

theorem LeafAt.shrink (l : LeafAt G D a x) (t : S ⊆ D)
    (ja : Joined G S) (m : a ∈ S) (k : y ∈ S) (ne : a ≠ y) : LeafAt G S a x := by
  have u : {a} ⊂ S :=
    ⟨singleton_subset_iff.mpr m,fun p => ne (mem_singleton.mp (p k)).symm⟩
  obtain ⟨v,mv,w,mw,_,e⟩ := ja.edge_out u (.single a)
  obtain rfl := mem_singleton.mp mv
  exact ⟨m,(l.2.2.2 w (t mw) e) ▸ mw,l.2.2.1,fun i h => l.2.2.2 i (t h)⟩

theorem LeafAt.delete (l : LeafAt G D a x) (j : Joined G D) :
    Joined G (D.erase a) := by
  have m := mem_erase.mpr ⟨l.2.2.1.ne.symm,l.2.1⟩
  obtain ⟨C,s,r,k⟩ := component G m
  have t : D = insert a C := by
    refine Subset.antisymm ?_ (insert_subset l.1 (s.1.trans (erase_subset _ _)))
    intro v mv
    apply j.spread (P:=fun i => i ∈ insert a C) l.1 (mem_insert_self _ _) _ mv
    intro u mu y my e h
    by_cases n : y = a
    · exact mem_insert.mpr (.inl n)
    apply mem_insert_of_mem
    rcases mem_insert.mp h with rfl|p
    · exact (l.2.2.2 y my e).symm ▸ k
    exact s.2 u p y (mem_erase.mpr ⟨n,my⟩) e
  have na : a ∉ C := fun h => (mem_erase.mp (s.1 h)).1 rfl
  rwa [t,erase_insert na]

theorem LeafAt.extend (l : LeafAt G D a x) (n : ¬G.Adj a z) :
    LeafAt G (insert z D) a x := by
  refine ⟨mem_insert_of_mem l.1,mem_insert_of_mem l.2.1,l.2.2.1,?_⟩
  intro y m e
  exact l.2.2.2 y ((mem_insert.mp m).resolve_left (by rintro rfl; contradiction)) e

theorem LeafAt.remove_other (l : LeafAt G D a x) (n : a ≠ b) (m : x ≠ b) :
    LeafAt G (D.erase b) a x :=
  ⟨mem_erase.mpr ⟨n,l.1⟩,mem_erase.mpr ⟨m,l.2.1⟩,l.2.2.1,
    fun i k => l.2.2.2 i (mem_erase.mp k).2⟩
end
end AHC.Path
