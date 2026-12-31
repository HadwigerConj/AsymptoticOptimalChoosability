import AsymptoticHadwiger.NoThree

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

def reaches (G : SimpleGraph ℕ) (z : ℕ) (S : Finset ℕ) :=
  ∃ v ∈ S, G.Adj z v

def contact (L : ι → ℕ → Prop) (S : Finset ℕ) (i : ι) :=
  ∃ v ∈ S, L i v

/-- A path from a starting vertex through one sample, stopping
as soon as the chosen label is met. -/
structure Leg (G : SimpleGraph ℕ) (L : ι → ℕ → Prop) (h i : ι)
    (z : ℕ) (S P : Finset ℕ) (x : ℕ) : Prop where
  sub : P ⊆ insert z S
  joined : Joined G P
  first : z ∈ P
  last : x ∈ P
  ends : x ≠ z
  two : ∃ c, Proper G P c
  label : L i x
  start : L h z
  unique : ∀ v ∈ P, L i v → v = x
  only : ∀ v ∈ P, L h v → v = z

theorem leg (a : Joined G S) (touch : reaches G z S) (hz : L h z)
    (n : ¬contact L S h) (m : contact L S i) (miss : ¬L i z) :
    ∃ P x, Leg G L h i z S P x := by
  obtain ⟨u,k,e⟩ := touch
  obtain ⟨v,b,c⟩ := m
  obtain ⟨P,s,d,f,t,x,l,r,g⟩ :=
    (a.add k e.symm).first (mem_insert_self _ _) (P := L i)
      ⟨v,mem_insert_of_mem b,c⟩
  refine ⟨P,x,s,d,f,l,fun eq => miss (eq ▸ r),t,r,hz,g,?_⟩
  intro y w o
  exact (mem_insert.mp (s w)).resolve_right (fun p => n ⟨y,p,o⟩)

namespace Leg
variable (a : Leg G L h i z S P x)
include a

theorem marked : Marked L P z := ⟨h,a.start,a.only⟩

theorem finish : Marked L P x := ⟨i,a.label,a.unique⟩

theorem final_mem : x ∈ S := (mem_insert.mp (a.sub a.last)).resolve_left a.ends

theorem extend (m : ¬contact L T i) (n : ¬L i b) (s : Q ⊆ insert b T) :
    Marked L (P ∪ Q) x := by
  refine ⟨i,a.label,?_⟩
  intro v w l
  rcases mem_union.mp w with e|e
  · exact a.unique v e l
  rcases mem_insert.mp (s e) with rfl|t
  · exact (n l).elim
  exact (m ⟨v,t,l⟩).elim

theorem sub_all (s : S ⊆ U) (m : z ∈ U) : P ⊆ U := a.sub.trans (insert_subset m s)

theorem joined_at (q : Joined G Q) (m : z ∈ Q) : Joined G (P ∪ Q) := by
  have e : {z} ⊂ P := ⟨singleton_subset_iff.mpr a.first,
    fun h => a.ends (mem_singleton.mp (h a.last))⟩
  obtain ⟨u,l,v,n,_,d⟩ := a.joined.edge_out e (Joined.single _)
  rw [mem_singleton.mp l] at d
  exact a.joined.union_edge q n m d.symm

end Leg
end
end AHC.Path
