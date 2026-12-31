import AsymptoticHadwiger.ContactTargets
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

/-- M consists of the chosen neighbours at the fixed ends. -/
structure BasePath (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop) (P E O M : Names) : Prop where
  path : TwoSides d.G P E O
  dis : Disjoint P M
  linked : Joined d.G (P ∪ M)
  sampled : Sampled d q y (P ∪ M)
  off : ∀ u ∈ O, ∀ x ∈ M, ¬d.G.Adj u x
  safe : ∀ i ∈ misses d P, ∀ x ∈ M, x ∉ exceptional d q y i
  full : ∀ i ∈ d.A, ∃ x ∈ P, L i x
  actual : ∀ i ∈ d.A, ∀ x ∈ P ∪ M, L i x → x ∉ exceptional d q y i → d.G.Adj x i

structure Accessible (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop) (P O W : Names) (a : ℝ) : Prop where
  region : Region d W a
  off : ∀ u ∈ O, ∀ x ∈ W, ¬d.G.Adj u x
  adj : a ≤ (near d.G P W).card
  many : ∀ i ∈ d.A, (contact L W i).Nonempty → a ≤ (contact L W i).card
  actual : ∀ i ∈ d.A, ∀ x ∈ W, L i x → x ∉ exceptional d q y i → d.G.Adj x i

theorem BasePath.exception (b : BasePath d q y L P E' O' M) (m : i ∈ misses d P) :
    ∃ x ∈ P, x ∈ exceptional d q y i := by
  obtain ⟨x,r,c⟩ := b.full i m.1
  exact ⟨x,r,by_contra fun n => m.2 x r (b.actual i m.1 x (mem_union_left _ r) c n)⟩

theorem BasePath.missed_piece (b : BasePath d p.q y L P E' O' M)
    (v : Extremal p F U d) (room : Room p) (hr : 2 < p.L) (test : TestBounds p y z)
    (pieces : ∀ W ∈ D, Accessible d p.q y L P O' W a)
    (j : Joint d p.q y D (fun W => W \ exceptions d p.q y P)
      (targets d L P (exceptions d p.q y P)) (P ∪ M) g) :
    ∃ i ∈ misses d P, (∀ x ∈ M, ¬L i x) ∧ ∀ W ∈ D, ∀ x ∈ W, ¬L i x := by
  obtain ⟨A,s,k,c⟩ := j
  obtain ⟨T,t,con,f,r⟩ := gather (D:=D) (L:=L) (Z:=exceptions d p.q y P)
    (S:=A) b.linked (fun W m => by obtain ⟨C,u,l,_⟩ := c W m; exact ⟨C,u,l⟩)
  have dis : Disjoint P (M ∪ T) :=
    disjoint_union_right.mpr ⟨b.dis,k.mono subset_union_left t⟩
  have u : Sampled d p.q y (P ∪ (M ∪ T)) := by
    rw [← union_assoc]
    exact s.mono (union_subset_union Subset.rfl t)
  have safe (i) (mi : i ∈ misses d P) (x) (hx : x ∈ T) :
      x ∉ exceptional d p.q y i := by
    obtain ⟨_,_,l⟩ := f x hx
    exact avoids (mem_sdiff.mp l).2 mi.1 (b.exception mi)
  have safe' (i) (mi : i ∈ misses d P) (x) (hx : x ∈ M ∪ T) :=
    (mem_union.mp hx).elim (b.safe i mi x) (safe i mi x)
  have off (u) (m : u ∈ O') (x) (l : x ∈ M ∪ T) : ¬d.G.Adj u x := by
    rcases mem_union.mp l with e|e
    · exact b.off _ m _ e
    obtain ⟨W,w,k⟩ := f x e
    exact (pieces W w).off _ m _ (mem_sdiff.mp k).1
  obtain ⟨i,mi,miss⟩ := test.remains v room hr b.path dis u con off safe'
  refine ⟨i,mi,fun x m e => miss x (mem_union_left _ m)
    (b.actual i mi.1 x (mem_union_right _ m) e (b.safe i mi x m)),?_⟩
  intro W w x xw e
  obtain ⟨u,m,l⟩ := r W w i mi.1 ⟨x,mem_filter.mpr ⟨xw,e⟩⟩
  obtain ⟨V,kv,hv⟩ := f u m
  exact miss u (mem_union_right _ m)
    ((pieces V kv).actual i mi.1 u (mem_sdiff.mp hv).1 l (safe i mi u m))
end
end AHC.State.Sample
