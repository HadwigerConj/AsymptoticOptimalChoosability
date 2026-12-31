import AsymptoticHadwiger.Components
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U X Y E O : Finset ℕ} {a x y : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι}

/-- Give a the neighbours of the whole set D. Only the graph on a and
the vertices outside D will be used. -/
def anchoredGraph (G : SimpleGraph ℕ) (D : Finset ℕ) (a : ℕ) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ (x = a ∧ ∃ v ∈ D, G.Adj v y) ∨
    (y = a ∧ ∃ v ∈ D, G.Adj v x))
  symm := by
    constructor
    rintro x y ⟨e,k|k|k⟩
    · exact ⟨e.symm,Or.inl k.symm⟩
    · exact ⟨e.symm,Or.inr (Or.inr k)⟩
    exact ⟨e.symm,Or.inr (Or.inl k)⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

theorem anchored_off (hx : x ≠ a) (hy : y ≠ a) :
    (anchoredGraph G D a).Adj x y ↔ G.Adj x y := by
  exact ⟨fun e => e.2.elim id (fun f => f.elim (fun g => (hx g.1).elim)
    (fun g => (hy g.1).elim)),fun e => ⟨e.ne,Or.inl e⟩⟩

theorem anchored_at (m : a ∈ D) (n : x ∉ D) :
    (anchoredGraph G D a).Adj a x ↔ ∃ v ∈ D, G.Adj v x := by
  have ne : a ≠ x := by rintro rfl; contradiction
  constructor
  · rintro ⟨_,e|e|e⟩
    · exact ⟨_,m,e⟩
    · exact e.2
    exact (ne e.1.symm).elim
  exact fun e => ⟨ne,Or.inr (Or.inl ⟨rfl,e⟩)⟩

theorem Joined.compress (jd : Joined G D) (m : a ∈ D) (s : Disjoint D S)
    (j : Joined G (D ∪ S)) : Joined (anchoredGraph G D a) (insert a S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases (show D ⊆ D ∪ S from subset_union_left).ssubset_or_eq with u|u
    · obtain ⟨b,hb,nb,c,v,hv,e⟩ := j.last u jd
      have bs := (mem_union.mp hb).resolve_left nb
      rw [erase_union_distrib,erase_eq_of_notMem nb] at c hv
      have t := ih _ (erase_ssubset bs) (s.mono_right (erase_subset _ _)) c
      rw [← insert_erase bs,insert_comm]
      rcases mem_union.mp hv with h|h
      · exact .add t (mem_insert_self _ _) ((anchored_at m nb).mpr ⟨v,h,e⟩)
      exact .add t (mem_insert_of_mem h) ⟨e.ne,Or.inl e⟩
    · have sub : S ⊆ D := u.symm ▸ (show S ⊆ D ∪ S from subset_union_right)
      have z : S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => disjoint_left.mp s (sub h) h
      rw [z]; exact .single _

theorem Joined.expand (jd : Joined G D) (m : a ∈ D) (s : Disjoint D S)
    (j : Joined (anchoredGraph G D a) (insert a S)) : Joined G (D ∪ S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      have n := disjoint_left.mp s m
      have lt : ({a} : Finset ℕ) ⊂ insert a S :=
        ⟨singleton_subset_iff.mpr (mem_insert_self _ _),
          fun k => n ((mem_singleton.mp (k (mem_insert_of_mem hx))) ▸ hx)⟩
      obtain ⟨b,hb,nb,c,v,hv,e⟩ := j.last lt (.single _)
      have ne := mt mem_singleton.mpr nb
      have bs := (mem_insert.mp hb).resolve_left ne
      have bd : b ∉ D := disjoint_right.mp s bs
      rw [erase_insert_of_ne (Ne.symm ne)] at c hv
      have t := ih _ (erase_ssubset bs) (s.mono_right (erase_subset _ _)) c
      rw [← insert_erase bs,union_insert]
      rcases mem_insert.mp hv with rfl|h
      · obtain ⟨i,u,g⟩ := (anchored_at m bd).mp e
        exact .add t (mem_union_left _ u) g
      have va : v ≠ a := by rintro rfl; exact n (mem_erase.mp h).2
      exact .add t (mem_union_right _ h) ((anchored_off va ne).mp e)
    rw [not_nonempty_iff_eq_empty.mp h,union_empty]
    exact jd
end
end AHC.Path
