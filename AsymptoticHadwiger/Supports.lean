import AsymptoticHadwiger.Reconnect
import AsymptoticHadwiger.ProfileCut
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

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}

variable {N K M' : Names} {o : ℝ}

/-- Growth using either a sampled independent set or the budget
supplied by projection. The tag B is empty for a fullness test. -/
def Supports (p : Params) (d : Data) (y : ℝ) (S I B : Names) :=
  (B = ∅ ∧ ∀ i ∈ d.A, ∃ v ∈ S, d.G.Adj v i) ∨
    ∃ i ∈ d.A, B = {i} ∧ (∃ v ∈ S, d.G.Adj v i) ∧
      (∀ v ∈ I, ¬d.G.Adj v i) ∧ ∀ v ∈ I, v ∉ exceptional d p.q y i

theorem Supports.row (h : Supports p d y S I B) (test : TestBounds p y z)
    (v : Extremal p F U d) (sub : I ⊆ d.O) (ind : d.G.IsIndepSet ↑I)
    (budget : Sampled d p.q y I ∨ Pass p.q p.θ d.E (B ∪ I)) : Row p d (B ∪ I) := by
  rcases h with ⟨rfl,_⟩|⟨i,lab,rfl,_,miss,safe⟩
  · rw [empty_union] at budget ⊢
    rcases budget with s|b
    · exact test.row s ind (by linarith only [test.card v s ind,test.limit]) v.toValid
    refine ⟨sub.trans subset_union_left,fun _ m _ _ n _ e => ind m n e.ne e,?_,?_,b⟩
    · exact fun _ m n => False.elim (v.off (sub m) n)
    exact fun e m n => False.elim (v.off (sub n) (v.marks e m).1)
  rw [singleton_union] at budget ⊢
  rcases budget with s|b
  · exact test.label_row v s ind lab miss safe
  have u := v.active lab
  have uniq (x) (a : x ∈ insert i I) (c : x ∈ d.L) : x = i :=
    (mem_insert.mp a).resolve_right fun m => v.off (sub m) c
  refine ⟨insert_subset (mem_union_right _ u) (sub.trans subset_union_left),?_,?_,?_,b⟩
  · intro x a l j c _ e
    have m := (mem_insert.mp a).resolve_left (fun eq => v.off l (eq.symm ▸ u))
    rcases mem_insert.mp c with rfl|n
    · exact miss _ m e
    exact ind m n e.ne e
  · intro x a l j c g e
    exact (v.actual x l j g e).ne ((uniq _ a l).trans (uniq _ c g).symm)
  intro e m a c
  obtain ⟨r,_,ne,t⟩ := v.marks e m
  have eq := uniq _ a r
  exact ne (eq.trans (uniq _ c (t.resolve_right (fun l => l (eq.symm ▸ lab)))).symm)

theorem Supports.bound (h : Supports p d y S I B) (test : TestBounds p y z)
    (v : Extremal p F U d) (room : Room p) (sub : S ⊆ d.O) (con : Joined d.G S)
    (isub : I ⊆ S) (ind : d.G.IsIndepSet ↑I)
    (budget : Sampled d p.q y I ∨ Pass p.q p.θ d.E (B ∪ I)) :
    p.L * (∑ u ∈ I, rounded p d u) < ∑ u ∈ S, rounded p d u := by
  have row := h.row test v (isub.trans sub) ind budget
  by_cases ne : I.Nonempty
  · apply lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg p.hb.le (Nat.cast_nonneg S.card)))
    apply full_growth v room sub con ne isub
    rcases h with ⟨rfl,hit⟩|⟨i,m,rfl,hit,_⟩
    · exact .inl ⟨hit,by simpa using row⟩
    exact .inr ⟨i,m,hit,by simpa using row⟩
  obtain ⟨x⟩ := (joined_iff.mp con).nonempty
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,mul_zero]
  exact weight_pos v room sub ⟨_,x.property⟩
end
end AHC.State.Sample
