import AsymptoticHadwiger.CellExpansion
import AsymptoticHadwiger.LocalFan

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

open Local

def Rooted (G : SimpleGraph V) (x : V) (S : Finset V) :=
  ∀ y ∈ S, ∃ m, Steps G (↑S : Set V) m x y

variable [DecidableEq V]

theorem path_set (p : Steps G (↑H : Set V) m x y) (b : y ∈ H) :
    ∃ S ⊆ H, y ∈ S ∧ S.card ≤ m+1 ∧ Rooted G x S := by
  induction p with
  | @nil y =>
    refine ⟨{y},singleton_subset_iff.mpr b,mem_singleton_self _,by simp,?_⟩
    intro z m
    rw [mem_singleton.mp m]
    exact ⟨0,.nil⟩
  | @cons x y z m a e p ih =>
    obtain ⟨S,s,c,l,u⟩ := ih b
    refine ⟨insert x S,insert_subset a s,mem_insert_of_mem c,
      (card_insert_le _ _).trans (Nat.succ_le_succ l),?_⟩
    intro v g
    rcases mem_insert.mp g with rfl|h
    · exact ⟨0,.nil⟩
    obtain ⟨n,q⟩ := u v h
    exact ⟨n+1,.cons (mem_insert_self _ _) e (q.mono (fun _ t => mem_insert_of_mem t))⟩

theorem Rooted.union (h : Rooted G x S) (g : Rooted G x T) : Rooted G x (S ∪ T) := by
  intro y a
  rcases mem_union.mp a with m|m
  · obtain ⟨n,p⟩ := h y m
    exact ⟨n,p.mono fun _ b => mem_union_left T b⟩
  obtain ⟨n,p⟩ := g y m
  exact ⟨n,p.mono fun _ b => mem_union_right S b⟩

theorem Diameter.span (h : Diameter G H k) (a : x ∈ H) (s : T ⊆ H) :
    ∃ S ⊆ H, T ⊆ S ∧ S.card ≤ T.card*(k+1) ∧ Rooted G x S := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,empty_subset _,by simp,by simp [Rooted]⟩
  | @insert y T no ih =>
    obtain ⟨b,t⟩ := insert_subset_iff.mp s
    obtain ⟨S,u,v,l,w⟩ := ih t
    obtain ⟨m,g,p⟩ := h x a y b
    obtain ⟨U,i,c,j,r⟩ := path_set p b
    refine ⟨S ∪ U,union_subset u i,insert_subset (mem_union_right S c)
      (v.trans subset_union_left),?_,w.union r⟩
    rw [card_insert_of_notMem no,add_mul,one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add l (j.trans (Nat.succ_le_succ g)))

theorem Diameter.connect (h : Diameter G H k) (m : T.Nonempty) (s : T ⊆ H) :
    ∃ S ⊆ H, T ⊆ S ∧ S.card ≤ T.card*(k+1) ∧ (G.induce (↑S : Set V)).Connected := by
  obtain ⟨x,b⟩ := m
  obtain ⟨S,u,v,l,w⟩ := h.span (s b) s
  refine ⟨S,u,v,l,?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x,v b⟩,?_⟩
  intro y
  obtain ⟨_,p⟩ := w y y.property
  exact p.reach (v b) y.property

end
end AHC.Cells
