import AsymptoticHadwiger.MixedTest
import AsymptoticHadwiger.DeleteBound
import AsymptoticHadwiger.FullExtension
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


theorem TestBounds.label_row (h : TestBounds p y z) (v : Extremal p F U d)
    (s : Sampled d p.q y S) (ind : d.G.IsIndepSet ↑S) (lab : i ∈ d.A)
    (miss : ∀ x ∈ S, ¬d.G.Adj x i) (safe : ∀ x ∈ S, x ∉ exceptional d p.q y i) :
    Row p d (insert i S) := by
  have u := v.active lab
  have uniq (x) (a : x ∈ insert i S) (b : x ∈ d.L) : x = i :=
    (mem_insert.mp a).resolve_right fun m => v.off (s.sub m) b
  refine ⟨insert_subset (mem_union_right _ u) (s.sub.trans subset_union_left),?_,?_,?_,
    h.mixed s ind miss safe (h.card v s ind)⟩
  · intro x a b j c _ e
    have m := (mem_insert.mp a).resolve_left (fun eq => v.off b (eq.symm ▸ u))
    rcases mem_insert.mp c with rfl|n
    · exact miss x m e
    exact ind m n e.ne e
  · intro x a b j c g e
    exact (v.actual x b j g e).ne ((uniq _ a b).trans (uniq _ c g).symm)
  intro e m a b
  obtain ⟨r,_,ne,t⟩ := v.marks e m
  have eq := uniq _ a r
  exact ne (eq.trans (uniq _ b (t.resolve_right (fun l => l (eq.symm ▸ lab)))).symm)

theorem weight_pos (v : Extremal p F U d) (room : Room p) (sub : S ⊆ d.O)
    (ne : S.Nonempty) : 0 < ∑ x ∈ S, rounded p d x :=
  sum_pos (fun _ m => p.hb.trans (v.rounded_lower room (sub m))) ne

theorem TestBounds.full (h : TestBounds p y z) (v : Extremal p F U d) (room : Room p)
    (s : Sampled d p.q y S) (j : Joined d.G S) (all : ∀ i ∈ d.A, ∃ x ∈ S, d.G.Adj x i)
    (sub : I ⊆ S) (ind : d.G.IsIndepSet ↑I) :
    2 * (∑ x ∈ I, rounded p d x) < ∑ x ∈ S, rounded p d x := by
  by_cases e : I.Nonempty
  · have l : (I.card:ℝ) ≤ z^2 := by
      linarith only [h.card v (s.mono sub) ind,h.limit]
    have r := h.row (s.mono sub) ind l v.toValid
    have b := full_growth v room s.sub j e sub (Or.inl ⟨all,r⟩)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right p.hl
      (weight_pos v room (sub.trans s.sub) e).le)
      (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg p.hb.le (Nat.cast_nonneg _))) b)
  obtain ⟨x⟩ := (joined_iff.mp j).nonempty
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty,mul_zero]
  exact weight_pos v room s.sub ⟨_,x.property⟩

theorem TestBounds.actual (h : TestBounds p y z) (v : Extremal p F U d) (room : Room p)
    (s : Sampled d p.q y S) (hr : 2 < p.L) (L : Set ℕ) (labels : L ⊆ ↑d.A)
    (safe : ∀ i ∈ L, ∀ x ∈ S, x ∉ exceptional d p.q y i) :
    Growth d.G S (rounded p d) (fun i : L => fun x => d.G.Adj x i.val) (p.L-1) := by
  refine ⟨by linarith,fun _ m => p.hb.trans (v.rounded_lower room (s.sub m)),?_⟩
  intro T t j i seen J a ind no
  have b := a.trans t
  have row := h.label_row v (s.mono b) ind (labels i.property) no
    (fun _ m => safe _ i.property _ (b m))
  rw [show 1+(p.L-1)=p.L by ring]
  by_cases ne : J.Nonempty
  · have r := full_growth v room (t.trans s.sub) j ne a (Or.inr ⟨_,labels i.property,seen,row⟩)
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg p.hb.le (Nat.cast_nonneg _))) r
  obtain ⟨x,u,_⟩ := seen
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,mul_zero]
  exact weight_pos v room (t.trans s.sub) ⟨_,u⟩
end
end AHC.State.Sample
