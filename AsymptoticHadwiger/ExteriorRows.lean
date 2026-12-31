import AsymptoticHadwiger.PaletteStep
import AsymptoticHadwiger.ExteriorBudget
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}


theorem Outside.combine (c : b.Outside d Y) (a : b.Paired d) (v : Valid p F U d)
    (q : Row p d Q) (sub : Q ⊆ Y ∪ d.L) (r : Row p d P) (inside : P ⊆ b.H)
    (cross : ∀ x ∈ P, ∀ i ∈ Q ∩ b.border, ¬ d.G.Adj x i)
    (marks : ∀ e ∈ d.marks, e.1 ∈ Q → e.2 ∉ P)
    (pass : Pass p.q p.θ d.E (Q ∪ P)) : Row p d (Q ∪ P) := by
  have op := inside.trans a.inside
  have old (i) (h : i ∈ Q ∪ P) (l : i ∈ d.L) : i ∈ Q :=
    (mem_union.mp h).resolve_right (fun u => v.off (op u) l)
  have h (x) (m : x ∈ P) (y) (l : y ∈ Q) (u : y ∈ d.O ∪ d.A) (e : d.G.Adj x y) : False := by
    have ext : y ∈ Y ∪ d.A := mem_union.mpr ((mem_union.mp u).imp_left
      (fun o => (mem_union.mp (sub l)).resolve_right (v.off o)))
    exact cross x m y (mem_inter.mpr ⟨l,c.touch _ (inside m) _ ext e⟩) e
  refine ⟨union_subset q.sub r.sub,?_,?_,?_,pass⟩
  · intro x hx ox y hy uy e
    rcases mem_union.mp hx with l|l <;> rcases mem_union.mp hy with m|m
    · exact q.edge _ l ox _ m uy e
    · exact h _ m _ l (mem_union_left _ ox) e.symm
    · exact h _ l _ m uy e
    exact r.edge _ l ox _ m uy e
  · exact fun _ i l _ j m => q.label _ (old _ i l) l _ (old _ j m) m
  · intro e he i j
    have u := old _ i (v.marks _ he).1
    exact (mem_union.mp j).elim (q.mark _ he u) (marks _ he u)

theorem Witnesses.join (w : Witnesses p d b W) (a : b.Paired d) (v : Valid p F U d)
    (c : b.Outside d Y) (r : Row p (b.exterior d W Y) Q)
    (unique : (Q ∩ b.border).card ≤ 1) (m : i ∈ b.border) (hi : i ∈ Q) :
    Row p d (Q ∪ W i) := by
  have u := w.row i m
  refine c.combine a v (w.restore_row a v c r) r.sub (u.down (subset_insert _ _))
    (w.inside i m) ?_ ?_ (w.append_budget a v c r m hi)
  · intro x hx y hy
    have eq := card_le_one.mp unique y hy i (mem_inter.mpr ⟨hi,m⟩)
    subst y
    have t : i ∈ d.O ∪ d.A := mem_union.mpr
      ((mem_union.mp m).imp (fun u => a.ordinary u) (fun u => a.active u))
    exact u.edge _ (mem_insert_of_mem hx) (a.inside (w.inside _ m hx)) _ (mem_insert_self _ _) t
  · intro e he x y
    have hit := w.hit m y
    have mark : (e.1,i) ∈ b.moveMarks d W Y :=
      mem_filter.mpr ⟨mem_image.mpr ⟨e,he,by simp [hit]⟩,r.sub hi⟩
    exact r.mark _ mark x hi

def blocked (d : Data) (P : Names) := P.biUnion (partners d)

theorem Witnesses.join_empty (w : Witnesses p d b W) (a : b.Paired d) (v : Valid p F U d)
    (c : b.Outside d Y) (r : Row p (b.exterior d W Y) Q)
    (inside : P ⊆ b.H) (row : Row p d P) (miss : Q ∩ b.border = ∅)
    (unmarked : Q ∩ blocked d P = ∅)
    (pass : Pass p.q p.θ ((b.exterior d W Y).E + keep (project P d.E)) Q)
    (small : loadOn p.q Q (project P d.E) ≤ p.θ) : Row p d (Q ∪ P) := by
  refine c.combine a v (w.restore_row a v c r) r.sub row inside ?_ ?_ ?_
  · simp [miss]
  · intro e he i j
    have z : e.1 ∈ partners d e.2 :=
      mem_image.mpr ⟨e,mem_filter.mpr ⟨he,Or.inr rfl⟩,if_neg (v.marks _ he).2.2.1⟩
    have k : e.1 ∈ Q ∩ blocked d P := mem_inter.mpr ⟨i,mem_biUnion.mpr ⟨e.2,j,z⟩⟩
    simp [unmarked] at k
  · rw [union_comm]
    exact (w.restore_budget a v c r.sub pass).insert_set p.hq p.one p.ht row.pass le_rfl small

theorem blocked_bound {M : ℝ} (u : ∀ i ∈ P, ((incident d i).card:ℝ) ≤ M) :
    ((blocked d P).card:ℝ) ≤ P.card * M := by
  have z : ((blocked d P).card:ℝ) ≤ ∑ i ∈ P, ((partners d i).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  apply z.trans
  simpa using sum_le_sum (s := P) (fun i h =>
    (Nat.cast_le.mpr (show (partners d i).card ≤ (incident d i).card from card_image_le)).trans
      (u i h))
end Boundary

end
end AHC.State
