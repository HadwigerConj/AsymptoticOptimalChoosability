import AsymptoticHadwiger.SeparateCopies

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open AHC.Path
namespace Boundary
variable {b : Boundary} {x y i j : ℕ} {Q J : Names}

variable {W : ℕ → Names} {A B E : Images} {P T S Z : Names} {q θ : ℝ}
variable {Y : Names}

structure Outside (b : Boundary) (d : Data) (Y : Names) : Prop where
  sub : Y ⊆ d.O
  pairs : b.paired ⊆ Y
  disj : Disjoint Y b.H
  touch : ∀ x ∈ b.H, ∀ y ∈ Y ∪ d.A, d.G.Adj x y → y ∈ b.border

def moveMarks (b : Boundary) (d : Data) (W : ℕ → Names) (Y : Names) :=
  (d.marks.image (fun e => (e.1,b.target W e.2))).filter (fun e => e.2 ∈ Y ∪ d.L)

def exterior (b : Boundary) (d : Data) (W : ℕ → Names) (Y : Names) : Data :=
  {d with
    O := Y, w := 0
    marks := b.moveMarks d W Y
    E := reattach (b.target W) d.E + allCopies d.E W b.border}

theorem Outside.disjoint (c : b.Outside d Y) (a : b.Paired d) (v : Valid p F U d) :
    Disjoint (Y ∪ d.L) b.H := disjoint_union_left.mpr
  ⟨c.disj,v.disj.symm.mono_right a.inside⟩

theorem Outside.contains (c : b.Outside d Y) (a : b.Paired d) (v : Valid p F U d) :
    b.border ⊆ Y ∪ d.L :=
  union_subset (c.pairs.trans subset_union_left) ((a.active.trans v.active).trans subset_union_right)

theorem Witnesses.exterior_valid (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (c : b.Outside d Y) :
    Valid p F U (b.exterior d W Y) := by
  have sub : (b.exterior d W Y).live ⊆ d.live := union_subset_union c.sub Subset.rfl
  refine ⟨?_,v.disj.mono_left c.sub,v.active,v.symm,v.actual,v.clique,v.sparse,
    ?_,?_,?_,fun _ _ => le_rfl,?_⟩
  · obtain ⟨m⟩ := v.model
    exact ⟨⟨m.b,fun _ i => m.sub _ (sub i),fun _ i => m.name _ (sub i),
      fun _ i => m.connected _ (sub i),fun _ i _ j => m.separate _ (sub i) _ (sub j),
      fun _ i _ j => m.edges _ (sub i) _ (sub j)⟩⟩
  · intro e he
    obtain ⟨m,l⟩ := mem_filter.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    obtain ⟨i,_,ne,ok⟩ := v.marks z hz
    refine ⟨i,l,?_,?_⟩
    · change z.1 ≠ b.target W z.2
      intro eq
      rcases target_cases b W z.2 with r|r
      · exact ne (eq.trans r)
      exact (w.row _ r.1).mark z hz (mem_insert.mpr (Or.inl eq)) (mem_insert_of_mem r.2)
    · rcases ok with l|l
      · exact Or.inl (by
          change b.target W z.2 ∈ d.L
          rw [w.fixed (fun u => v.off (a.inside u) l)]
          exact l)
      exact Or.inr l
  · intro i hi
    obtain ⟨u,n,m⟩ := v.cert i hi
    have fix := w.fixed (show i ∉ b.H from fun z => n (mem_union_left _ (a.inside z)))
    refine ⟨u,fun z => n (sub z),?_⟩
    rw [show (b.exterior d W Y).E = reattach (b.target W) d.E + allCopies d.E W b.border
      from rfl,incidence_add]
    exact m.trans_le ((reattach_incidence (w.idem a v) p.hq fix _).trans
      (le_add_of_nonneg_right (incidence_nn p.hq _ _)))
  · intro I hi
    rcases Multiset.mem_add.mp hi with m|m
    · obtain ⟨J,hj,rfl⟩ := Multiset.mem_map.mp m
      obtain ⟨u,l,k⟩ := v.images J hj
      rw [card_image_of_injOn (redirect_inj (w.idem a v) J)]
      refine ⟨redirect_inside ?_ u,l,k⟩
      intro i hu
      rcases target_cases b W i with r|r
      · rwa [r]
      exact v.live_sub (a.border_live v r.1)
    exact w.copies_valid a v m
  · simp [exterior]

theorem Witnesses.exterior_gain (w : Witnesses p d b W) (a : b.Paired d)
    (v : Valid p F U d) (c : b.Outside d Y) {m : ℝ}
    (drop : m + Y.card ≤ (d.O.card:ℝ)) :
    score p U d - adjustment p U (b.exterior d W Y) ≤
      value p d - p.β*m + p.β * (p.θ * b.H.card) := by
  have marks : ((b.moveMarks d W Y).card:ℝ) ≤ d.marks.card :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)
  have sub : ((Y ∪ d.L).card:ℝ) ≤ d.live.card :=
    Nat.cast_le.mpr (card_le_card (union_subset_union c.sub Subset.rfl))
  rw [score_eq]
  simp only [adjustment,exterior,Data.live,cost_add,reattach_cost (w.idem a v)] at *
  linarith only [mul_le_mul_of_nonneg_left sub p.hb.le,mul_le_mul_of_nonneg_left drop p.hb.le,
    mul_le_mul_of_nonneg_left w.copies_cost_le p.hb.le,mul_le_mul_of_nonneg_left marks p.hx]
end Boundary

end
end AHC.State
