import AsymptoticHadwiger.CellPack
import AsymptoticHadwiger.CellTargets

namespace AHC.Cells
open Finset Levels
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B C H S T U W X Y E : Finset V}
  {x y v : V} {p D a b z : ℝ} {n m k t r s : ℕ}

variable {d : Sizes} {P M : V → Finset V} {q : ℝ}

variable [DecidableEq V]

theorem Setting.first (g : Setting G H d) (l : n ≤ d.L) :
    ∃ A : Finset V, A.card = n ∧ ∃ P M, Pack G H A P d ∧ Marked G H A P M d := by
  induction n with
  | zero =>
    refine ⟨∅,rfl,fun _ => ∅,fun _ => ∅,?_,?_⟩
    · constructor <;> simp
    constructor <;> simp [owners]
  | succ n ih =>
    obtain ⟨A,a,P,M,h,m⟩ := ih (by omega)
    obtain ⟨C,c⟩ := h.core g (by omega)
    obtain ⟨S,s,b,t,T,u,v,z⟩ := m.first g (by omega) c
    obtain ⟨x⟩ := b.nonempty
    have no := h.fresh c s x.property
    exact ⟨insert x.val A,by rw [card_insert_of_notMem no,a],_,_,
      h.add c s x.property b t,m.add no u v z⟩

def Many (G : SimpleGraph V) (A U : Finset V) (P : V → Finset V) (q : ℝ) :=
  ∀ x ∈ U, x ∉ A → ∃ T ⊆ A, q ≤ T.card ∧
    ∀ i ∈ T, ∃ v ∈ P x, ∃ w ∈ P i, G.Adj v w

theorem Many.add (h : Many G A U P q) (u : A ⊆ U) (no : x ∉ U)
    (big : ∃ T ⊆ A, q ≤ T.card ∧ ∀ i ∈ T, ∃ v ∈ S, ∃ w ∈ P i, G.Adj v w) :
    Many G A (insert x U) (change P x S) q := by
  intro y m out
  rcases mem_insert.mp m with rfl|l
  · obtain ⟨T,s,t,a⟩ := big
    refine ⟨T,s,t,?_⟩
    intro i b
    rw [change_self,change_old (u (s b)) no]
    exact a _ b
  obtain ⟨T,s,t,a⟩ := h y l out
  refine ⟨T,s,t,?_⟩
  intro i b
  rw [change_old l no,change_old (u (s b)) no]
  exact a _ b

theorem Setting.second (g : Setting G H d) (a : A.card = d.L)
    (pack : Pack G H A P d) (mark : Marked G H A P M d) (l : n ≤ d.L) :
    ∃ U : Finset V, A ⊆ U ∧ U.card = d.L+n ∧ ∃ Q,
      Pack G H U Q d ∧ Marked G H A Q M d ∧ Many G A U Q d.q := by
  induction n with
  | zero =>
    exact ⟨A,Subset.rfl,a,P,pack,mark,fun _ m b => (b m).elim⟩
  | succ n ih =>
    obtain ⟨U,u,f,Q,h,m,p⟩ := ih (by omega)
    obtain ⟨C,c⟩ := h.core g (by omega)
    obtain ⟨S,s,b,t,z⟩ := m.second g a c
    obtain ⟨x⟩ := b.nonempty
    have no := h.fresh c s x.property
    exact ⟨insert x.val U,u.trans (subset_insert _ _),by rw [card_insert_of_notMem no,f]; omega,
      _,h.add c s x.property b t,m.change_out (fun v => no (u v)) S,p.add u no z⟩

end
end AHC.Cells
