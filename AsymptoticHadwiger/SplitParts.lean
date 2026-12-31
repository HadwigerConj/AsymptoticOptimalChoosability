import AsymptoticHadwiger.SeparateParts
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}


theorem Parts.split (r : Parts G W D) (m : C ∈ D) (s : Z ⊆ C)
    (ne : (C \ Z).Nonempty) (bad : ¬ Joined G (C \ Z)) :
    ∃ D', Parts G (W \ Z) D' ∧ D'.card = D.card + 1 := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨I,u,j,t⟩ := component G hx
  let J := (C \ Z) \ I
  have f : ClosedPart G (C \ Z) J := u.compl
  have ni : I.Nonempty := ⟨x,t⟩
  have nj : J.Nonempty := by
    by_contra no
    have eq : I = C \ Z := Subset.antisymm u.1
      (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp no))
    exact bad (eq ▸ j)
  have ij : Disjoint I J := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)
  have ic : I ⊆ C := u.1.trans sdiff_subset
  have jc : J ⊆ C := f.1.trans sdiff_subset
  have out (P) (w : P ∈ D.erase C) : Disjoint P C :=
    r.apart P (mem_erase.mp w).2 C m (mem_erase.mp w).1
  have nm (P) (w : P ⊆ C) (a : P.Nonempty) : P ∉ D.erase C := by
    rintro p
    obtain ⟨i,b⟩ := a
    exact disjoint_left.mp (out P p) b (w b)
  have ni' : I ∉ insert J (D.erase C) := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun e => disjoint_left.mp ij t (e ▸ t), nm _ ic ni⟩
  have close (P) (h : ClosedPart G (C \ Z) P) : ClosedPart G (W \ Z) P := by
    constructor
    · intro i hi
      exact mem_sdiff.mpr ⟨(r.closed C m).1 (mem_sdiff.mp (h.1 hi)).1,(mem_sdiff.mp (h.1 hi)).2⟩
    intro i hi v hv e
    exact h.2 i hi v (mem_sdiff.mpr ⟨(r.closed C m).2 i
      (mem_sdiff.mp (h.1 hi)).1 v (mem_sdiff.mp hv).1 e,(mem_sdiff.mp hv).2⟩) e
  refine ⟨insert I (insert J (D.erase C)),⟨?_,?_,?_,?_⟩,?_⟩
  · intro P p
    simp only [mem_insert] at p
    rcases p with rfl|rfl|z
    · exact ni
    · exact nj
    exact r.ne _ (mem_erase.mp z).2
  · intro P p
    simp only [mem_insert] at p
    rcases p with rfl|rfl|z
    · exact close _ u
    · exact close _ f
    have k := r.closed P (mem_erase.mp z).2
    exact ⟨fun _ w => mem_sdiff.mpr ⟨k.1 w,fun b => disjoint_left.mp (out P z) w (s b)⟩,
      fun i w v hv e => k.2 i w v (mem_sdiff.mp hv).1 e⟩
  · intro P p T a l
    simp only [mem_insert] at p a
    rcases p with rfl|rfl|p <;> rcases a with rfl|rfl|a
    · exact (l rfl).elim
    · exact ij
    · exact ((out _ a).mono_right ic).symm
    · exact ij.symm
    · exact (l rfl).elim
    · exact ((out _ a).mono_right jc).symm
    · exact (out _ p).mono_right ic
    · exact (out _ p).mono_right jc
    exact r.apart _ (mem_erase.mp p).2 _ (mem_erase.mp a).2 l
  · intro i hi
    obtain ⟨P,p,a⟩ := r.cover i (mem_sdiff.mp hi).1
    by_cases e : P = C
    · subst P
      by_cases b : i ∈ I
      · exact ⟨I,mem_insert_self _ _,b⟩
      exact ⟨J,mem_insert_of_mem (mem_insert_self _ _),
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,(mem_sdiff.mp hi).2⟩,b⟩⟩
    exact ⟨P,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨e,p⟩)),a⟩
  rw [card_insert_of_notMem ni',card_insert_of_notMem (nm _ jc nj),card_erase_add_one m]
end
end AHC.State.Sample
