import AsymptoticHadwiger.ThreePaths

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {T U : Finset ℕ} {a b z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

/-- Two leaves of a spanning tree, obtained by retaining the attachment
vertex of the first leaf while finding the second. -/
theorem Joined.two_leaves (j : Joined G T) (size : 3 ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T.erase x, Joined G (T.erase x) ∧ Joined G (T.erase y) ∧
      Joined G ((T.erase x).erase y) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
  have lt : {v} ⊂ T := by
    refine ⟨singleton_subset_iff.mpr hv, fun k => ?_⟩
    have := card_le_card k
    rw [card_singleton] at this
    omega
  obtain ⟨x,hx,_,jx,u,hu,e⟩ := j.last lt (.single _)
  have small : {u} ⊂ T.erase x := by
    refine ⟨singleton_subset_iff.mpr hu,fun k => ?_⟩
    have := card_le_card k
    rw [card_singleton] at this
    have := card_erase_add_one hx
    omega
  obtain ⟨y,hy,ny,jxy,_⟩ := jx.last small (.single _)
  refine ⟨x,hx,y,hy,jx,?_,jxy⟩
  have une : u ≠ y := fun eq => ny (by simp [eq])
  have jy := Joined.add jxy (mem_erase.mpr ⟨une,hu⟩) e
  rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨(mem_erase.mp hy).1.symm,hx⟩)] at jy
  exact jy

/-- Lemma 8. There are at most two private vertices in a connected set. -/
theorem Growth.no_three (h : Growth G U w hit r) (j : Joined G U)
    (ha : a ∈ U) (hb : b ∈ U) (hz : z ∈ U)
    (ma : Marked hit U a) (mb : Marked hit U b) (mz : Marked hit U z)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) : False := by
  classical
  obtain ⟨S,su,js,sa,sb,sz,c,col⟩ := h.bipartite_triple j ha hb hz ma mb mz
  let A : Finset ℕ := {a,b,z}
  have small : A ⊆ S := insert_subset sa (insert_subset sb (singleton_subset_iff.mpr sz))
  have three : A.card = 3 := by simp [A,ab,az,bz]
  have mark (i) (hi : i ∈ A) : Marked hit U i := by
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  let C := S.powerset.filter fun T => A ⊆ T ∧ Joined G T
  have mem (T) : T ∈ C ↔ T ⊆ S ∧ A ⊆ T ∧ Joined G T := by simp [C]
  obtain ⟨T,ht,minT⟩ := exists_min_image C Finset.card
    ⟨S,(mem _).mpr ⟨Subset.rfl,small,js⟩⟩
  obtain ⟨ts,at',jt⟩ := (mem _).mp ht
  have leaf (i) (hi : i ∈ T) (ji : Joined G (T.erase i)) : i ∈ A := by
    by_contra miss
    have a' : A ⊆ T.erase i := by
      intro u hu
      exact mem_erase.mpr ⟨fun e => miss (e ▸ hu),at' hu⟩
    exact (card_lt_card (erase_ssubset hi)).not_ge
      (minT _ ((mem _).mpr ⟨(erase_subset _ _).trans ts,a',ji⟩))
  obtain ⟨x,hx,y,hy,jx,jy,jxy⟩ := jt.two_leaves (three ▸ card_le_card at')
  have ex : ∃ v ∈ A, v ∉ ({x,y} : Finset ℕ) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [three]
    have := card_insert_le x ({y} : Finset ℕ)
    rw [card_singleton] at this
    omega
  obtain ⟨v,hv,other⟩ := ex
  simp only [mem_insert,mem_singleton,not_or] at other
  exact h.two_ends (ts.trans su) jt (col.mono ts) hx hy
    (mem_erase.mpr ⟨other.2,mem_erase.mpr ⟨other.1,at' hv⟩⟩)
    (mark x (leaf x hx jx)) (mark y (leaf y (mem_erase.mp hy).2 jy)) (mark v hv) jxy

end AHC.Path
