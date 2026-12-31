import AsymptoticHadwiger.GraphPath

namespace AHC.Path
open Finset SimpleGraph
variable {G : SimpleGraph ℕ} {S : Finset ℕ}

/-- The constructive description of connected sets used by the path proofs
agrees with Mathlib connectivity of the induced graph. -/
theorem joined_iff : Joined G S ↔ (G.induce (S : Set ℕ)).Connected := by
  constructor
  · intro h
    induction h with
    | single x =>
      rw [coe_singleton]
      exact Connected.of_subsingleton
    | @add T v x _ hx edge ih =>
      let f : G.induce (T : Set ℕ) →g G.induce (↑(insert v T) : Set ℕ) :=
        { toFun := fun y => ⟨y.val,mem_insert_of_mem y.property⟩
          map_rel' := fun a => a }
      rw [connected_iff_exists_forall_reachable]
      refine ⟨f ⟨x,hx⟩,?_⟩
      rintro ⟨y,hy⟩
      rcases mem_insert.mp hy with rfl | m
      · exact Adj.reachable edge
      · exact (ih ⟨x,hx⟩ ⟨y,m⟩).map f
  · intro h
    classical
    obtain ⟨x⟩ := h.nonempty
    let C := S.powerset.filter (Joined G)
    have mem (Y) : Y ∈ C ↔ Y ⊆ S ∧ Joined G Y := by simp [C]
    have pos : C.Nonempty :=
      ⟨{x.val},(mem _).mpr ⟨singleton_subset_iff.mpr x.property,.single _⟩⟩
    obtain ⟨T,mT,maxT⟩ := exists_max_image C Finset.card pos
    obtain ⟨sub,j⟩ := (mem T).mp mT
    have non : T.Nonempty := card_pos.mp (lt_of_lt_of_le (by simp : 0 < ({x.val} : Finset ℕ).card)
      (maxT _ ((mem _).mpr ⟨singleton_subset_iff.mpr x.property,.single _⟩)))
    obtain ⟨a,ha⟩ := non
    have closed {u v : ↑(S : Set ℕ)} (hu : u.val ∈ T)
        (e : (G.induce (S : Set ℕ)).Adj u v) : v.val ∈ T := by
      have b := maxT (insert v.val T) ((mem _).mpr
        ⟨insert_subset v.property sub,.add j hu e⟩)
      by_contra nv
      rw [card_insert_of_notMem nv] at b
      omega
    have all (v : ↑(S : Set ℕ)) : v.val ∈ T := by
      have r := (reachable_iff_reflTransGen _ _).mp (h ⟨a,sub ha⟩ v)
      induction r with
      | refl => exact ha
      | tail _ e ih => exact closed ih e
    have eq := Subset.antisymm sub (fun v hv => all ⟨v,hv⟩)
    exact eq ▸ j

end AHC.Path
