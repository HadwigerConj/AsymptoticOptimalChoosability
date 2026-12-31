import AsymptoticHadwiger.FiniteScores
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

/-- The graph and conflict relation affect the optimum only through the
finite family of rows. This avoids enumerating graphs on the ambient ℕ. -/
theorem finite_scores (p : Params) (F : SimpleGraph ℕ) (U : Names)
    (q : 0 < p.q) (b : ℝ) :
    ((fun d => score p U (optimise p d)) ''
      {d | Valid p F U d ∧ b ≤ score p U d}).Finite := by
  let N := ⌈((3 + 2*p.β)*U.card - b)/(p.β*p.q^p.R)⌉₊
  have f := U.powerset.finite_toSet
  let J := Names × Names × Names × Names × Finset (ℕ × ℕ) × Finset Names × ℝ
  let eval : J → ℝ := fun z =>
    let (O,L,A,C,M,R,c) := z
    gain p O L (best p O L R) +
      p.β * (2 * (U.card : ℝ) - (O ∪ L).card - O.card - c) +
      2 * C.card - p.ξ * M.card - p.τ * A.card
  have finite := f.prod (f.prod (f.prod (f.prod ((U ×ˢ U).powerset.finite_toSet.prod
    (U.powerset.powerset.finite_toSet.prod (finite_prices p.q U N))))))
  apply (finite.image eval).subset
  rintro _ ⟨e,⟨v,lo⟩,rfl⟩
  have ol : e.O ⊆ U := fun _ i => v.live_sub (mem_union_left _ i)
  have ll : e.L ⊆ U := fun _ i => v.live_sub (mem_union_right _ i)
  have cert : e.cert ⊆ U := fun x hx => (v.cert x hx).1
  have pairs : e.marks ⊆ U ×ˢ U := by
    intro z hz
    have m := v.marks z hz
    exact mem_product.mpr ⟨ll m.1,v.live_sub m.2.1⟩
  have rowsSub : rows p e ⊆ U.powerset := fun Q h =>
    mem_powerset.mpr ((in_rows.mp h).sub.trans v.live_sub)
  exact ⟨(e.O,e.L,e.A,e.cert,e.marks,rows p e,cost p.q e.E),
    ⟨mem_powerset.mpr ol,mem_powerset.mpr ll,mem_powerset.mpr (v.active.trans ll),
      mem_powerset.mpr cert,mem_powerset.mpr pairs,mem_powerset.mpr rowsSub,
      v.cost_mem q lo⟩,rfl⟩

theorem maximum_state (q : 0 < p.q) (minor : HadAtMost F p.t) (initial : Valid p F U d) :
    ∃ e, Extremal p F U e := by
  let C := {e | Valid p F U e ∧ score p U d ≤ score p U e}
  let f := fun e => score p U (optimise p e)
  have cp : IsCompact (f '' C) := (finite_scores p F U q (score p U d)).isCompact
  have ne : (f '' C).Nonempty := ⟨f d,d,⟨initial,le_rfl⟩,rfl⟩
  obtain ⟨_,⟨e,⟨v,_⟩,rfl⟩,mx⟩ := cp.exists_isMaxOn ne continuous_id.continuousOn
  have bestVal (z) (hz : z ∈ C) : score p U z ≤ f e :=
    (show Valid p F U z from hz.1).improve.trans (mx ⟨z,hz,rfl⟩)
  refine ⟨optimise p e,v.optimise,minor,?_⟩
  intro z vz
  rcases le_total (score p U d) (score p U z) with le|le
  · exact bestVal _ ⟨vz,le⟩
  · exact le.trans (bestVal _ ⟨initial,le_rfl⟩)

end
end AHC.State
