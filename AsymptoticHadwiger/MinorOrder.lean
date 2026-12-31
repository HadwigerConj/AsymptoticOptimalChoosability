import AsymptoticHadwiger.DegreeEstimates
import AsymptoticHadwiger.RecordParts

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {a b c : V}

variable {J : SimpleGraph V}

def Represents (G J : SimpleGraph V) (U : Finset V) (P : V → Set V) :=
  Family G U P ∧ ∀ x ∈ U, ∀ y ∈ U, J.Adj x y → Link G P x y

omit [DecidableEq V] in
theorem Represents.identity (G : SimpleGraph V) (U : Finset V) :
    Represents G G U (fun x => {x}) :=
  ⟨Family.trivial _ _,fun x _ y _ e => ⟨x,rfl,y,rfl,e⟩⟩

omit [DecidableEq V] in
theorem Represents.restrict (h : Represents G J U P) (sub : A ⊆ U) :
    Represents G J A P :=
  ⟨h.1.restrict sub,fun x a y b => h.2 x (sub a) y (sub b)⟩

theorem Represents.order [Fintype V] (h : Represents G J U P)
    (minor : HadAtMost G t) (ht : 0 < t) :
    ∃ r : V → ℕ, Set.InjOn r ↑U ∧ ∀ x ∈ U, (Records.next J r U x).card ≤ limit t := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with e|u
    · subst U
      exact ⟨fun _ => 0,by simp⟩
    obtain ⟨x,m,low⟩ := h.1.thin minor ht u
    obtain ⟨r,inj,bound⟩ := ih _ (erase_ssubset m) (h.restrict (erase_subset _ _))
    let f (v : V) := if v = x then 0 else r v + 1
    refine ⟨f,?_,?_⟩
    · intro a ma b mb eq
      by_cases e : a = x
      · subst a
        by_contra ne
        simp [f,Ne.symm ne] at eq
      by_cases g : b = x
      · subst b
        simp [f,e] at eq
      exact inj (mem_erase.mpr ⟨e,ma⟩) (mem_erase.mpr ⟨g,mb⟩)
        (by simpa [f,e,g] using eq)
    intro v a
    by_cases eq : v = x
    · subst v
      apply le_trans _ low.le
      apply card_le_card
      intro w z
      obtain ⟨b,_,link⟩ := mem_filter.mp z
      exact mem_filter.mpr ⟨b,h.2 _ m _ b link⟩
    apply le_trans _ (bound v (mem_erase.mpr ⟨eq,a⟩))
    apply card_le_card
    intro w z
    obtain ⟨b,l,link⟩ := mem_filter.mp z
    have diff : w ≠ x := by
      rintro rfl
      simp [f] at l
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨diff,b⟩,by simpa [f,eq,diff] using l,link⟩
end
end AHC.Levels
