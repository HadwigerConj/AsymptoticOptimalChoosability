import AsymptoticHadwiger.RoundLift

namespace AHC.Schedule.Timing.Input
open Finset Coin Filter Real Levels Local Cells
open Cells.Prepared
set_option synthInstance.maxSize 512
noncomputable section
open scoped Classical
variable {u : Schedule} {A : u.Timing} {V C : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {lists : V → Finset C} {t p q n : ℕ} {L B : ℝ}
  (P : A.Input G lists L t B) {x y : V} {c : C}

variable [DecidableEq C] {R : V → Finset C} {U W : Finset V} {i : Fin u.L}
variable {j : Fin t} {ψ : ℝ} {k : C × Finset V}

structure Order (i : Fin u.L) (q : ℕ) where
  rank : V → ℕ
  inj : Set.InjOn rank ↑(P.groupAt i q)
  bound : ∀ x ∈ P.groupAt i q, (Records.next G rank (P.groupAt i q) x).card ≤ limit t

omit [DecidableEq C] in
theorem order (minor : HadAtMost G t) (i : Fin u.L) (q : ℕ) : Nonempty (P.Order i q) := by
  obtain ⟨r,a,b⟩ := (Represents.identity G (P.groupAt i q)).order minor P.big
  exact ⟨r,a,b⟩

variable {P} (O : P.Order i q)

def Order.later (x : V) := Records.next G O.rank (P.groupAt i q) x

omit [DecidableEq C] in
theorem Order.later_mem : y ∈ O.later x ↔
    y ∈ P.groupAt i q ∧ O.rank x < O.rank y ∧ G.Adj x y := mem_filter

theorem Order.greedy (base : V → C) (sub : U ⊆ P.groupAt i q)
    (n : ∀ x ∈ U, (U ∩ O.later x).card < (R x).card) : Solves G U R := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with e|d
    · subst U
      exact ⟨base,by simp,by simp⟩
    obtain ⟨x,a,first⟩ := exists_min_image U O.rank d
    have b := erase_subset x U
    obtain ⟨f,m,g⟩ := ih (U.erase x) (erase_ssubset a) (b.trans sub)
      (fun y l => (card_le_card (inter_subset_inter b Subset.rfl)).trans_lt (n y (b l)))
    obtain ⟨c,k,z⟩ := exists_mem_notMem_of_card_lt_card
      ((card_image_le (s := U ∩ O.later x) (f := f)).trans_lt (n x a))
    have legal (y : V) (h : y ∈ U) (e : G.Adj x y) : c ≠ f y := by
      have lt := lt_of_le_of_ne (first y h) (fun l => e.ne (O.inj (sub a) (sub h) l))
      exact fun r => z (mem_image.mpr ⟨y,
        mem_inter.mpr ⟨h,O.later_mem.mpr ⟨sub h,lt,e⟩⟩,r.symm⟩)
    refine ⟨fun y => if y = x then c else f y,?_,?_⟩
    · intro y h
      dsimp only
      split_ifs with eq
      · exact eq.symm ▸ k
      exact m _ (mem_erase.mpr ⟨eq,h⟩)
    intro y h v s e
    dsimp only
    split_ifs with eq l l
    · exact (e.ne (eq.trans l.symm)).elim
    · subst y
      exact legal v s e
    · subst v
      exact (legal y h e.symm).symm
    exact g y (mem_erase.mpr ⟨eq,h⟩) v (mem_erase.mpr ⟨l,s⟩) e

end
end AHC.Schedule.Timing.Input
