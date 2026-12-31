import AsymptoticHadwiger.Extremal
namespace AHC.State
open Finset AHC.Path
noncomputable section

variable {t : ℕ} {L : Names} {J : ℕ → ℕ → Prop}

def OrderedLabels (t : ℕ) (L : Names) (J : ℕ → ℕ → Prop) :=
  ∃ f : ℕ → ℕ, Set.InjOn f ↑L ∧ (∀ v ∈ L, f v < L.card) ∧
    ∀ v ∈ L, ∃ B : Names, B.card < t ∧ ∀ y ∈ L, f y < f v → J v y → y ∈ B

theorem sparse_iff_ordered (noLoop : ∀ x ∈ L, ¬ J x x) : Sparse t L J ↔ OrderedLabels t L J := by
  constructor
  · clear noLoop
    intro s
    induction L using Finset.strongInductionOn with
    | _ L ih =>
      by_cases ne : L.Nonempty
      · obtain ⟨v,hv,B,c,r⟩ := s L Subset.rfl ne
        have less := card_erase_lt_of_mem hv
        have sub := erase_subset v L
        obtain ⟨g,inj,lt,order⟩ := ih (L.erase v) (erase_ssubset hv)
          (fun W hw => s W (hw.trans sub))
        let f := fun x => if x = v then (L.erase v).card else g x
        have bound (x) (hx : x ∈ L) (n : x ≠ v) :
            f x = g x ∧ f x < (L.erase v).card := by
          simp only [f, if_neg n]
          exact ⟨trivial,lt _ (mem_erase.mpr ⟨n,hx⟩)⟩
        have last : f v = (L.erase v).card := if_pos rfl
        refine ⟨f,?_,?_,?_⟩
        · intro x hx y hy eq
          by_cases a : x = v
          · subst x
            by_contra b
            exact (bound y hy (Ne.symm b)).2.ne (eq.symm.trans last)
          by_cases b : y = v
          · subst y
            exact ((bound x hx a).2.ne (eq.trans last)).elim
          exact inj (mem_erase.mpr ⟨a,hx⟩) (mem_erase.mpr ⟨b,hy⟩)
            ((bound x hx a).1.symm.trans (eq.trans (bound y hy b).1))
        · intro x hx
          by_cases e : x = v
          · rwa [e,last]
          exact (bound x hx e).2.trans less
        · intro x hx
          by_cases e : x = v
          · subst x
            exact ⟨B,c,fun y hy _ => r y hy⟩
          obtain ⟨C,small,good⟩ := order x (mem_erase.mpr ⟨e,hx⟩)
          refine ⟨C,small,?_⟩
          intro y hy l j
          have n : y ≠ v := by
            intro eq
            exact (l.trans (bound x hx e).2).ne ((congrArg f eq).trans last)
          apply good y (mem_erase.mpr ⟨n,hy⟩) _ j
          rwa [← (bound y hy n).1,← (bound x hx e).1]
      · rw [not_nonempty_iff_eq_empty.mp ne]
        exact ⟨id,Set.injOn_id _,by simp,by simp⟩
  · rintro ⟨f,inj,_,order⟩ W sub ne
    obtain ⟨x,hx,maximal⟩ := exists_max_image W f ne
    obtain ⟨B,c,r⟩ := order x (sub hx)
    have loop := noLoop _ (sub hx)
    refine ⟨x,hx,B,c,?_⟩
    intro y hy e
    exact r y (sub hy) ((maximal y hy).lt_of_ne
      (fun eq => loop (inj (sub hy) (sub hx) eq ▸ e))) e

end
end AHC.State
