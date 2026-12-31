import AsymptoticHadwiger.HeavyNeighbour

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

variable {a : ℕ} {k : ι}

/-- A second neighbour of the first end misses each label missed
by the leg if seeing the terminal label forces a small weight. -/
theorem Leg.missed (l : Leg G L h i z S P x) (g : Growth G U w L r)
    (ps : P ⊆ U) (au : a ∈ U) (bu : b ∈ U)
    (az : G.Adj z a) (off : ¬reaches G a S) (out : a ∉ S)
    (za : L k z) (ak : ¬L k a) (sk : ¬contact L S k)
    (miss : ¬contact L P j)
    (other : L j b → G.Adj z b ∧ ¬reaches G b S)
    (small : L i b → w b ≤ 2*w a) :
    ¬L j b := by
  intro seen
  obtain ⟨bz,bs⟩ := other seen
  have bp : b ∉ P := fun p => miss ⟨b,p,seen⟩
  have mb : Marked L (insert b P) b :=
    ⟨j,seen,fun v m t => (mem_insert.mp m).resolve_right (fun q => miss ⟨_,q,t⟩)⟩
  by_cases hit : L i b
  · have ap : a ∉ P := fun p => az.ne ((mem_insert.mp (l.sub p)).resolve_right out).symm
    have apart (v) (m : v ∈ P) (e : G.Adj v a) : v = z :=
      (mem_insert.mp (l.sub m)).resolve_right (fun t => off ⟨_,t,e.symm⟩)
    have ma : Marked L (insert a P) z := by
      refine ⟨k,za,?_⟩
      intro v m t
      have q := (mem_insert.mp m).resolve_left (fun e => ak (e ▸ t))
      exact (mem_insert.mp (l.sub q)).resolve_right (fun u => sk ⟨_,u,t⟩)
    exact (small hit).not_gt (l.heavy g ps au bu ap bp az bz apart ma mb)
  have mx : Marked L (insert b P) x := by
    refine ⟨i,l.label,fun v m t => ?_⟩
    exact l.unique v ((mem_insert.mp m).resolve_left (fun e => hit (e ▸ t))) t
  exact (g.restrict (insert_subset bu ps)).private_leaf bp l.joined l.last l.first
    mx mb l.marked bz.symm (fun v m e =>
      (mem_insert.mp (l.sub m)).resolve_right (fun t => bs ⟨_,t,e⟩))

end
end AHC.Path
