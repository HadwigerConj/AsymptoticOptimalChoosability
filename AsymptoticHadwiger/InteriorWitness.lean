import AsymptoticHadwiger.BoundaryRows
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}


theorem Paired.border_out (a : b.Paired d) (v : Valid p F U d) (m : x ∈ b.border) :
    x ∉ b.H := by
  intro u
  rcases mem_union.mp m with l|l
  · exact disjoint_left.mp a.disj u l
  exact v.off (a.inside u) (v.active (a.active l))

theorem Paired.rep_label (a : b.Paired d) (v : Valid p F U d) (m : x ∈ b.border) :
    b.rep x ∈ b.labels := by
  by_cases n : x ∈ b.seconds
  · exact mem_union_left _ (a.moved n).1
  have h : x ∈ b.labels := mem_union.mpr ((mem_union.mp m).imp_left
    (fun u => (mem_union.mp u).resolve_right n))
  rwa [a.fixed v (mem_union_right _ h)]

theorem Paired.interpret (a : b.Paired d) (v : Valid p F U d)
    (r : Row p (b.interior d) Q) (m : x ∈ b.border) (mem : b.rep x ∈ Q) :
    Row p d (insert x (Q ∩ b.H)) := by
  by_cases n : x ∈ b.seconds
  case neg =>
    rw [rep,if_neg n] at mem
    exact (a.old_row v r).down (insert_subset mem inter_subset_left)
  have k := (a.moved n).1
  have o : insert x (Q ∩ b.H) ⊆ d.O :=
    insert_subset (a.ordinary (mem_union_right _ n)) (inter_subset_right.trans a.inside)
  have desc (i) (hi : i ∈ insert x (Q ∩ b.H)) :
      b.rep i ∈ Q ∧ i ∈ b.part (b.rep i) := by
    rcases mem_insert.mp hi with rfl|u
    · refine ⟨mem,?_⟩
      rw [part,if_pos k]
      exact mem_insert_of_mem (mem_singleton.mpr (a.moved n).2.symm)
    rw [a.fixed v (mem_union_left _ (mem_inter.mp u).2)]
    exact ⟨(mem_inter.mp u).1,b.self_part i⟩
  have inj : Set.InjOn b.rep ↑(insert x (Q ∩ b.H)) := by
    intro i hi j hj eq
    rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|w
    · rfl
    · have z := (mem_inter.mp w).2
      rw [a.fixed v (mem_union_left _ z)] at eq
      exact (disjoint_left.mp a.disj z (mem_union_left _ (eq ▸ k))).elim
    · have z := (mem_inter.mp u).2
      rw [a.fixed v (mem_union_left _ z)] at eq
      exact (disjoint_left.mp a.disj z (mem_union_left _ (eq.symm ▸ k))).elim
    rw [a.fixed v (mem_union_left _ (mem_inter.mp u).2),
      a.fixed v (mem_union_left _ (mem_inter.mp w).2)] at eq
    exact eq
  refine ⟨o.trans subset_union_left,?_,fun _ hi l => (v.off (o hi) l).elim,
    fun _ e i => (v.off (o i) (v.marks _ e).1).elim,?_⟩
  · intro i hi _ j hj _ e
    obtain ⟨u,g⟩ := desc i hi
    obtain ⟨w,l⟩ := desc j hj
    have ne : b.rep i ≠ b.rep j := fun eq => e.ne (inj hi hj eq)
    exact a.independent r u w ne ⟨ne,i,g,j,l,e⟩
  · have b' : Pass p.q p.θ (reattach b.rep d.E) Q := r.pass
    apply b'.lift_hits p.hq p.one a.idem _ inj (fun _ _ _ _ u => a.redirect_hit u)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (desc _ hj).1

open Real
theorem Paired.cover {δ ε a : ℝ} {hd : 0 < δ} {t : ℕ} {ht : 1 < (t:ℝ)}
    (g : b.Paired d) (h : Extremal (paperParams δ hd t ht) F U d)
    (hs : δ ≤ 0.01) (n : (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100)) :
    let p := paperParams δ hd t ht
    let L := (t:ℝ)^(δ^2/25)
    let z := (t:ℝ)^(-0.001:ℝ)
    let K := value p d - p.β*a/2
    p.τ ≤ p.β * ε/20 → 2*(2*(t:ℝ)^(1+δ^2/100))*(L^2*z) ≤ ε*t/20 →
    ε*t/5 ≤ a → 0 ≤ a → 0 ≤ K → a + b.H.card ≤ (d.O.card:ℝ) →
    ∃ μ, FixedMass b.kept (Row p (b.interior d)) (due p (b.interior d)) K μ ∧
      ∀ I ∈ tests p (b.interior d), throughSet b.kept μ I ≤ price ((t:ℝ)^(-0.029:ℝ)) I := by
  intro p L z K tau costB big nn pos drop
  exact h.interior_cover hs (g.valid h) n tau costB big nn pos (g.charge h drop)
    (fun _ row => h.row_size (g.old_row h.toValid row))

end Boundary

end
end AHC.State
