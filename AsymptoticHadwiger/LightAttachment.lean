import AsymptoticHadwiger.LightSample
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}
variable {k : ι} {f : ℕ → ℕ} {n : ℕ}


theorem EndData.short_miss (l : EndData G D hit b x) (mn : MinimumFor G hit F D z)
    (edge : ∃ v ∈ (D.erase b).erase x, G.Adj v z) :
    ∃ i ∈ F, PrivateAt hit D b i ∧ ¬hit i z := by
  obtain ⟨i,m,h,u⟩ := mn.shorter l.leaf.1 l.leaf.2.1 l.leaf.2.2.1.ne l.conn edge
  have only (v) (t : v ∈ D) (e : hit i v) : v = b := by
    by_contra n
    by_cases eq : v = x
    · obtain ⟨a,p,q⟩ := l.skip i (eq ▸ e)
      exact u a p q
    exact u _ (mem_erase.mpr ⟨eq,mem_erase.mpr ⟨n,t⟩⟩) e
  obtain ⟨v,p,e⟩ := mn.1 i m
  exact ⟨i,m,⟨only _ p e ▸ e,only⟩,h⟩

/-- In a light piece, a boundary vertex other than b can touch D-b
only at the neighbour of b on the path. -/
theorem LightSample.attach (s : LightSample G w hit δ D S b z)
    (mn : MinimumFor G hit F D z) (ba : b ≠ a) (ax : a ≠ x) (aD : a ∈ D)
    (l : EndData G D hit b x) (con : Joined G D)
    (ma : PrivateAt hit D a i) (mb : PrivateAt hit D b k)
    (high : ∀ v ∈ D, δ*w b < w v)
    (o : O ⊆ D.erase b) (no : a ∉ O)
    (touch : z ∈ O ∨ ∃ v ∈ O, G.Adj v z) (seen : ∃ u ∈ S, hit k u) (bz : b ≠ z) :
    z ∉ D ∧ hit k z ∧ (∀ j, (∃ u ∈ S, hit j u) → hit j z) ∧
      ∀ v ∈ D.erase b, G.Adj v z ↔ v = x := by
  obtain ⟨hz,large,miss⟩ := s.sees ba aD l.leaf con ma mb high o no touch seen
  have out (m : z ∈ D) := bz (mb.2 z m hz).symm
  have cov (j) := s.covers (i:=j) (mem_insert_self _ _) s.link large.le
  refine ⟨out,hz,cov,?_⟩
  let V := (D.erase b).erase x
  have sub : V ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
  have nb (v) (m : v ∈ V) := (mem_erase.mp (mem_erase.mp m).2).1
  have bV : b ∉ V := fun m => nb b m rfl
  have aV : a ∈ V := mem_erase.mpr ⟨ax,mem_erase.mpr ⟨ba.symm,aD⟩⟩
  have only (v) (m : v ∈ D.erase b) (e : G.Adj v z) : v = x := by
    by_contra ne
    have vm : v ∈ V := mem_erase.mpr ⟨ne,m⟩
    obtain ⟨j,_,p,h⟩ := l.short_miss mn ⟨v,vm,e⟩
    have mark : Marked hit (insert b (insert z V ∪ S)) b := by
      refine ⟨j,p.1,?_⟩
      intro u uT k
      apply (mem_insert.mp uT).resolve_right
      intro t
      have a := (mem_union.mp t).resolve_right (fun d => h (cov j ⟨u,d,k⟩))
      have d := (mem_insert.mp a).resolve_left (fun eq => h (eq ▸ k))
      exact nb u d (p.2 u (sub d) k)
    have mz : Marked hit (insert z V) z := by
      refine ⟨k,hz,?_⟩
      intro u t q
      exact (mem_insert.mp t).resolve_right (fun d => nb u d (mb.2 u (sub d) q))
    have t : D ⊆ insert z (D ∪ S) := subset_union_left.trans (subset_insert _ _)
    have u := insert_subset (t l.leaf.1) (union_subset
      (insert_subset (mem_insert_self _ _) (sub.trans t))
      (subset_union_right.trans (subset_insert _ _)))
    apply (s.growth.restrict u).no_detour bV aV bz (l.conn.add vm e) s.joined s.reach s.link
      _ _ mark mz ma.1 (fun h => ba (ma.2 b l.leaf.1 h)) (fun u k => ma.2 u (sub k)) miss
    · intro y m
      have pos := s.growth.positive y (mem_insert_of_mem (mem_union_right D m))
      linarith only [s.light y m,pos]
    intro y m e
    exact (mem_erase.mp m).1 (l.leaf.2.2.2 y (sub m) e)
  obtain ⟨y,m,e⟩ := touch.resolve_left (fun h => out (mem_erase.mp (o h)).2)
  exact fun v h => ⟨only v h,fun eq => ((only y (o m) e).trans eq.symm) ▸ e⟩
end
end AHC.Path
