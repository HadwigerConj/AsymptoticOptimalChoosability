import AsymptoticHadwiger.CellFamilies
import AsymptoticHadwiger.RetainedMinor

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable {d : Sizes} {P M : V → Finset V} {q : ℝ}

variable [DecidableEq V] [Fintype V]

theorem Pack.density (pack : Pack G H U P d) (minor : HadAtMost G t) (ht : 0 < t)
    (u : A ⊆ U) (p : Many G A U P q) :
    ((U \ A).card:ℝ)*q ≤ 2*limit t*U.card := by
  let Q (i : V) : Set V := ↑(P i)
  have h : Represents G (quotient G U Q) U Q :=
    ⟨pack.family,fun _ _ _ _ e => e.2.2.2⟩
  apply h.high minor ht q sdiff_subset
  intro x m
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  obtain ⟨T,s,c,l⟩ := p x a b
  refine c.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i j
  have ne : x ≠ i := fun e => b (e.symm ▸ s j)
  exact mem_filter.mpr ⟨u (s j),a,u (s j),ne,l i j⟩

/-- Two equally large families give a minor with average degree
at least q/2. -/
theorem Setting.density (g : Setting G H d) (minor : HadAtMost G t) (ht : 0 < t) :
    d.q ≤ 4*limit t := by
  obtain ⟨A,a,P,M,pack,mark⟩ := g.first le_rfl
  obtain ⟨U,u,f,Q,h,_,p⟩ := g.second a pack mark le_rfl
  have b := h.density minor ht u p
  have v : (U \ A).card = d.L := by
    have := compl_card u
    omega
  rw [v,f,Nat.cast_add] at b
  have pos : 0 < (d.L:ℝ) := by exact_mod_cast g.bounds.sets
  apply le_of_mul_le_mul_left _ pos
  linarith only [b]

theorem balanced_of_bounds (minor : HadAtMost G t) (ht : 0 < t)
    (pos : 0 ≤ p) (degree : Bounded G H D)
    (choose : ∀ N : ℕ, 2*H.card ≤ 3*N → N ≤ H.card →
      ∃ d : Sizes, d.p = p ∧ d.D = D ∧ Bounds d N ∧ 4*limit t < d.q) :
    Balanced G H p := by
  rcases cut_or_expand G H pos with done|⟨X,s,l,q⟩
  · exact done
  obtain ⟨d,rfl,rfl,b,z⟩ := choose X.card l (card_le_card s)
  exact (z.not_ge ((show Setting G X d from ⟨b,degree.sub s,q⟩).density minor ht)).elim

end
end AHC.Cells
