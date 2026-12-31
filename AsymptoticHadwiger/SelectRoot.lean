import AsymptoticHadwiger.RootAdvance
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}

namespace Run
variable {z : Run p} {i : Roots p.S p.t} {reward : ℝ}


theorem Live.take (h : p.Sound) (live : Live F z)
    (good : Stage.Candidate p z.stage I) (m : Sum.inl j ∈ F)
    (pass : ∀ x ∈ Stage.marked p z.stage I, p.G.Adj x j.val)
    (high : 2*p.ξ ≤ rootWeight p.G p.S p.t p.w I (Sum.inl j)) :
    ∃ y, Live (F.erase (Sum.inl j)) y ∧
      gain y = gain z + rootWeight p.G p.S p.t p.w I (Sum.inl j) - target z := by
  let J := I.filter fun x => p.G.Adj x j.val
  have sub : J ⊆ I := filter_subset _ _
  have avail := sub.trans good.1
  have eq : rootWeight p.G p.S p.t p.w I (Sum.inl j) = ∑ x ∈ J, p.w x := by
    simp only [rootWeight,J,sum_filter]
  rw [eq] at high ⊢
  obtain ⟨ok,r⟩ := live
  obtain ⟨a,real,off,dest⟩ := r.family.destination ok m pass J
  have add := piece_valid (F:=F) (j:=j) ok avail (good.2.1.1.1.mono sub)
    (fun x k => (mem_filter.mp k).2.symm) high a
  obtain ⟨Q,fam,mass_eq⟩ := r.family.enlarge h ok m avail add dest
  have more : z.stage.count < p.t :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (card_pos.mpr ⟨_,m⟩)) r.count
  have valid := ok.select h more good sub real off
  refine ⟨advance z (.inl j) (Stage.select p z.stage a J) Q,
    ⟨valid,r.next m fam rfl ?_ le_rfl ?_⟩,r.gain_after m mass_eq⟩
  · intro v k
    by_cases prev : v.val ∈ z.stage.A
    · have ne : (Sum.inl v : Roots p.S p.t) ≠ .inl j :=
        fun e => r.family.exposed v prev (e.symm ▸ m)
      simp only [Stage.select,if_pos prev,advance,Function.update_of_ne ne,r.created v prev]
    have va := (mem_insert.mp k).resolve_right prev
    have vj : v = j := Subtype.ext (va.trans
      (dest.resolve_left (fun l => prev (va.symm ▸ l.1))).1)
    subst v
    simp [Stage.select,advance,prev]
  simp only [Stage.select,mass_eq]
  linarith only [sum_sdiff avail (f:=p.w)]

theorem Live.payment (h : p.Sound) (live : Live F z)
    (good : Stage.Candidate p z.stage I) (j : ↥p.S) :
    rootWeight p.G p.S p.t p.w I (Sum.inl j) ≤ 2 := by
  have b := (live.1.local_bound h good.1 good.2.1.1).2.2
  refine le_trans ?_ (b.trans (h.levels live.1.level).2)
  refine sum_le_sum ?_
  intro x e
  have nn := (h.weights _ (live.1.inside (live.1.avail (good.1 e)))).1
  split
  · exact le_rfl
  exact nn
end Run
end
end AHC.Earlier
