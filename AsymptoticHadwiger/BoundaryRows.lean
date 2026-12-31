import AsymptoticHadwiger.Boundary
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}


theorem Paired.split (a : b.Paired d) (v : Valid p F U d) :
    Disjoint b.H b.labels := by
  apply disjoint_left.mpr
  intro i hi m
  rcases mem_union.mp m with u|u
  · exact disjoint_left.mp a.disj hi (mem_union_left _ u)
  exact v.off (a.inside hi) (v.active (a.active u))

theorem Paired.labels_card (a : b.Paired d) (h : Extremal p F U d) :
    b.labels.card ≤ p.t := by
  obtain ⟨m⟩ := a.model h.toValid
  exact m.clique_bound h.minor subset_union_right a.clique

theorem Paired.valid (a : b.Paired d) (h : Extremal p F U d) :
    Valid p F U (b.interior d) := by
  refine ⟨a.model h.toValid,a.split h.toValid,Subset.rfl,fun i _ j _ e => (show (b.graph d).Adj i j from e).symm,
    fun _ _ _ _ e => e,fun _ u _ v n => a.clique u v n,?_,?_,?_,?_,?_,?_⟩
  · intro S s ne
    obtain ⟨i,hi⟩ := ne
    refine ⟨i,hi,S.erase i,(card_erase_lt_of_mem hi).trans_le
      ((card_le_card s).trans (a.labels_card h)),?_⟩
    exact fun _ hy e => mem_erase.mpr ⟨(show (b.graph d).Adj _ _ from e).ne.symm,hy⟩
  · simp [interior]
  · intro i hi
    obtain ⟨u,n,z⟩ := h.cert _ hi
    have fx : b.rep i = i := if_neg (fun m => n
      (mem_union_left _ (a.ordinary (mem_union_right _ m))))
    exact ⟨u,fun m => n (a.in_live h.toValid m),
      z.trans_le (reattach_incidence a.idem p.hq fx _)⟩
  · intro I hi
    obtain ⟨J,hj,rfl⟩ := Multiset.mem_map.mp hi
    obtain ⟨u,l,k⟩ := h.images J hj
    rw [card_image_of_injOn (redirect_inj a.idem J)]
    refine ⟨redirect_inside ?_ u,l,k⟩
    intro i hu
    by_cases m : i ∈ b.seconds
    · exact h.live_sub (mem_union_left _ (a.ordinary (mem_union_left _ (a.moved m).1)))
    rwa [rep,if_neg m]
  · exact fun _ _ => le_rfl
  · simp [interior]

theorem Paired.charge (a : b.Paired d) (h : Extremal p F U d)
    {m : ℝ} (drop : m + b.H.card ≤ (d.O.card:ℝ)) :
    score p U d - adjustment p U (b.interior d) ≤ value p d - p.β*m + p.τ*p.t := by
  apply adjustment_gain (p := p) (d := d) (e := b.interior d) (reattach_cost a.idem _ _) rfl (Nat.zero_le _) (a.labels_card h)
  have k : ((b.interior d).live.card:ℝ) ≤ d.live.card :=
    Nat.cast_le.mpr (card_le_card (a.in_live h.toValid))
  rw [show (b.interior d).O = b.H from rfl]
  linarith only [drop,k]

theorem Paired.independent (a : b.Paired d) (r : Row p (b.interior d) Q) :
    (b.graph d).IsIndepSet ↑Q := by
  intro x hx y hy n e
  rcases mem_union.mp (r.sub hx) with u|u
  · exact r.edge _ hx u _ hy (r.sub hy) e
  rcases mem_union.mp (r.sub hy) with w|w
  · exact r.edge _ hy w _ hx (r.sub hx) e.symm
  exact r.label _ hx u _ hy w (a.clique u w n)

theorem Paired.label_unique (a : b.Paired d) (r : Row p (b.interior d) Q)
    (xq : x ∈ Q) (xl : x ∈ b.labels) (yq : y ∈ Q) (yl : y ∈ b.labels) : x = y := by
  by_contra ne
  exact a.independent r xq yq ne (a.clique xl yl ne)

theorem Paired.old_row (a : b.Paired d) (v : Valid p F U d)
    (r : Row p (b.interior d) Q) : Row p d Q := by
  have sub : Q ⊆ b.kept := r.sub
  have fx (i) (hi : i ∈ Q) := a.fixed v (sub hi)
  have label (i) (hi : i ∈ Q) (li : i ∈ d.L) : i ∈ b.I := by
    rcases mem_union.mp (sub hi) with m|m
    · exact (v.off (a.inside m) li).elim
    rcases mem_union.mp m with u|u
    · exact (v.off (a.ordinary (mem_union_left _ u)) li).elim
    exact u
  have unique (i) (hi : i ∈ Q) (li : i ∈ d.L) (j) (hj : j ∈ Q) (lj : j ∈ d.L) : i = j :=
    a.label_unique r hi (mem_union_right _ (label i hi li)) hj (mem_union_right _ (label j hj lj))
  refine ⟨sub.trans (a.in_live v),?_,?_,?_,?_⟩
  · intro i hi _ j hj _ e
    exact a.independent r hi hj e.ne ⟨e.ne,i,b.self_part _,j,b.self_part _,e⟩
  · intro i hi li j hj lj e
    exact (v.actual i li j lj e).ne (unique _ hi li _ hj lj)
  · intro e he i j
    obtain ⟨li,_,ne,u⟩ := v.marks _ he
    exact ne (unique _ i li _ j (u.resolve_right (not_not.mpr (a.active (label _ i li)))))
  · have b' : Pass p.q p.θ (reattach b.rep d.E) Q := r.pass
    apply b'.lift_hits p.hq p.one a.idem
    · intro i m
      obtain ⟨j,hj,rfl⟩ := mem_image.mp m
      rwa [fx _ hj]
    · intro i hi j hj eq
      exact (fx i hi).symm.trans (eq.trans (fx j hj))
    · exact fun _ _ _ _ m => a.redirect_hit m

end Boundary

end
end AHC.State
