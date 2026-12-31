import AsymptoticHadwiger.PartialProfiles

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

/-- In the case where u and v cover the labels private at the last
end, the only neighbour of u in the path minus that end is its
penultimate vertex. -/
theorem FirstPath.paired_attachment
    (path : FirstPath d p.q y L P f n (rounded p d) (1+δ))
    (g : Growth d.G (insert u (insert v P)) (rounded p d) L (p.L-1))
    (left : FullAt d.G L P (f 0) (f 1) v) (edge : d.G.Adj (f 0) v)
    (odd : reaches d.G u (parity f n 1)) (share : SharesAt L P (f n) u)
    (miss : ¬SharesAt L P (f 0) u) (partialU : ¬CoversAt L P (f n) u)
    (pair : pairCovers L P (f n) u v)
    (mn : ∀ T ⊆ insert u (insert v P), Joined d.G T →
      AHC.Path.Meets L (↑d.A) T → P.card ≤ T.card) :
    ∀ w ∈ P.erase (f n), d.G.Adj w u ↔ w = f (n-1) := by
  obtain ⟨ends,_,b⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have sub : P ⊆ insert u (insert v P) := (subset_insert _ _).trans (subset_insert _ _)
  have m := sub ends.left.1
  obtain ⟨i,pr,hit⟩ := share
  obtain ⟨h,ah,uniq⟩ := path.left
  have no : ¬d.G.Adj (f 0) u := g.different_profiles m (mem_insert_self _ _)
    ah (fun t => miss ⟨h,⟨ah,uniq⟩,t⟩) hit (fun t => ends.diff (pr.2 _ ends.left.1 t))
  unfold CoversAt at partialU
  push Not at partialU
  obtain ⟨j,a,uj⟩ := partialU
  have inc : profileLe L (f 0) v := by
    intro k e
    by_contra n
    exact g.different_profiles m (mem_insert_of_mem (mem_insert_self _ _))
      e n ((pair _ a).resolve_left uj) (fun t => ends.diff (a.2 _ ends.left.1 t)) edge
  let T := (P.erase (f n)).erase (f (n-1))
  have ts : T ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have at' : f 0 ∈ T :=
    mem_erase.mpr ⟨ends.other.symm,mem_erase.mpr ⟨ends.diff,ends.left.1⟩⟩
  have full : AHC.Path.Meets L (↑d.A) (insert u (insert v (T.erase (f 0)))) := by
    intro k l
    by_cases p : PrivateAt L P (f n) k
    · exact (pair _ p).elim (fun h => ⟨_,mem_insert_self _ _,h⟩)
        (fun h => ⟨_,mem_insert_of_mem (mem_insert_self _ _),h⟩)
    have seen : ∃ x ∈ P.erase (f n), L k x := by
      by_contra! bad
      have only (x) (a : x ∈ P) (b : L k x) : x = f n :=
        by_contra fun n => bad x (mem_erase.mpr ⟨n,a⟩) b
      obtain ⟨x,u,e⟩ := path.full _ l
      exact p ⟨only x u e ▸ e,only⟩
    have see : ∃ x ∈ T, L k x := by
      obtain ⟨x,u,e⟩ := seen
      by_cases eq : x = f (n-1)
      · exact b.skip k (eq ▸ e)
      exact ⟨_,mem_erase.mpr ⟨eq,u⟩,e⟩
    obtain ⟨x,u,e⟩ := see
    by_cases eq : x = f 0
    · exact ⟨_,mem_insert_of_mem (mem_insert_self _ _),inc k (eq ▸ e)⟩
    exact ⟨_,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨eq,u⟩)),e⟩
  have only (w) (r : w ∈ P.erase (f n)) (e : d.G.Adj w u) : w = f (n-1) := by
    by_contra ne
    have diff : w ≠ f 0 := fun eq => no (eq ▸ e)
    have wt : w ∈ T := mem_erase.mpr ⟨ne,r⟩
    have l := ends.left.shrink ts b.conn at' wt diff.symm
    have adj := (left.2 _ (mem_erase.mpr ⟨l.2.2.1.ne.symm,ts l.2.1⟩)).mpr rfl
    have conn := ((l.delete b.conn).add
      (mem_erase.mpr ⟨l.2.2.1.ne.symm,l.2.1⟩) adj).add
      (mem_insert_of_mem (mem_erase.mpr ⟨diff,wt⟩)) e
    have bound := mn _ (insert_subset_insert u (insert_subset_insert v
      ((erase_subset _ _).trans ts))) conn full
    have one := card_erase_add_one ends.right.1
    have two := card_erase_add_one
      (mem_erase.mpr ⟨ends.right.2.2.1.ne.symm,ends.right.2.1⟩)
    have three := card_erase_add_one at'
    have c := card_insert_le v (T.erase (f 0))
    have d := card_insert_le u (insert v (T.erase (f 0)))
    unfold T at *
    omega
  obtain ⟨w,o,e⟩ := odd
  exact fun x r => ⟨only x r,fun a =>
    ((only w (path.odd_inside.1 o) e.symm).trans a.symm) ▸ e.symm⟩

end
end AHC.State.Sample
