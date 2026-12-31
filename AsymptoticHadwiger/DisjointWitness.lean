import AsymptoticHadwiger.InteriorAccounting
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

open Matching
variable {μ : Names → ℝ} {K s : ℝ}

variable {M : Finset Index} {err : ℝ}

def chosen (b : Boundary) (M : Finset Index) (i : ℕ) :=
  (M.filter fun e => e.2 = i).biUnion (fun e => e.1 ∩ b.H)

structure Witnesses (p : Params) (d : Data) (b : Boundary) (W : ℕ → Names) : Prop where
  inside : ∀ i ∈ b.border, W i ⊆ b.H
  row : ∀ i ∈ b.border, Row p d (insert i (W i))
  disj : ∀ i ∈ b.border, ∀ j ∈ b.border, i ≠ j → Disjoint (W i) (W j)

theorem chosen_eq (m : DisjointEdges M b.vertices) {e : Index} (he : e ∈ M) :
    b.chosen M e.2 = e.1 ∩ b.H := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,u⟩ := mem_biUnion.mp hi
    obtain ⟨jm,eq⟩ := mem_filter.mp hj
    have same : j = e := by
      by_contra n
      exact disjoint_left.mp (m j jm e he n) (mem_insert_self _ _)
        (mem_insert.mpr (Or.inl eq))
    exact same ▸ u
  · exact fun hi => mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,hi⟩

theorem chosen_empty (n : i ∉ M.image Prod.snd) : b.chosen M i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨e,he,_⟩ := mem_biUnion.mp hx
  exact n (mem_image.mpr ⟨e,mem_filter.mp he⟩)

theorem Interior.chosen_witnesses (w : Interior p d b K s μ) (a : b.Paired d) (v : Valid p F U d)
    (sub : M ⊆ b.edges μ) (m : DisjointEdges M b.vertices) :
    Witnesses p d b (b.chosen M) := by
  constructor
  · intro i _ x u
    obtain ⟨_,_,z⟩ := mem_biUnion.mp u
    exact (mem_inter.mp z).2
  · intro i hi
    by_cases u : i ∈ M.image Prod.snd
    · obtain ⟨e,he,rfl⟩ := mem_image.mp u
      rw [chosen_eq m he]
      exact w.edge_row a v (sub he)
    rw [chosen_empty u]
    exact v.singleton (a.border_live v hi)
  · intro i _ j _ n
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,xu⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,xz⟩ := mem_biUnion.mp hy
    obtain ⟨um,ui⟩ := mem_filter.mp hu
    obtain ⟨zm,zj⟩ := mem_filter.mp hz
    have ne : u ≠ z := fun e => n (ui.symm.trans ((congrArg Prod.snd e).trans zj))
    exact disjoint_left.mp (m _ um _ zm ne) (mem_insert_of_mem xu) (mem_insert_of_mem xz)

theorem chosen_value (p : Params) (d : Data) (sub : M ⊆ b.edges μ)
    (m : DisjointEdges M b.vertices) :
    ∑ i ∈ b.border, due p d i * partWeight d (b.chosen M i) =
      ∑ e ∈ M, benefit p d b e := by
  have inj : Set.InjOn Prod.snd (M : Set Index) := by
    intro i hi j hj eq
    by_contra ne
    exact disjoint_left.mp (m i hi j hj ne) (mem_insert_self _ _) (mem_insert.mpr (Or.inl eq))
  have s : M.image Prod.snd ⊆ b.border := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (mem_edges.mp (sub he)).2.1
  rw [← sum_subset s (fun i _ n => by simp [chosen_empty (b := b) n,partWeight]),
    sum_image inj]
  exact sum_congr rfl fun _ he => by rw [chosen_eq m he]; rfl

theorem Interior.witnesses (w : Interior p d b K s μ) (a : b.Paired d)
    (h : Extremal p F U d) (nn : 0 ≤ err)
    (matchable : ∃ ν, Law (b.edges μ) b.vertices (mass μ) err ν) :
    ∃ P ⊆ b.H, Row p d P ∧ ∃ W, Witnesses p d b W ∧
    (∑ i ∈ b.H, due p d i * d.w i) - err*p.t ≤
      (K - ∑ i ∈ b.border, due p d i) * partWeight d P +
        ∑ i ∈ b.border, due p d i * partWeight d (W i) := by
  obtain ⟨P,sub,r,best⟩ := best_ordinary p d b
  obtain ⟨ν,l⟩ := matchable
  obtain ⟨M,sM,m,lo⟩ := l.weighted (w := benefit p d b)
    (fun _ he => (w.benefit_le a h.toValid he).1)
  refine ⟨P,sub,r,_,w.chosen_witnesses a h.toValid sM m,?_⟩
  rw [chosen_value p d sM m]
  change (1-err) * expected p d b μ ≤ _ at lo
  linarith only [lo,w.account a h.toValid best,
    mul_le_mul_of_nonneg_left (w.expected_le a h) nn]
end Boundary

end
end AHC.State
