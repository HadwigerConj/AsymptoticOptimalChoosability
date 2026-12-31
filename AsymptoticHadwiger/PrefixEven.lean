import AsymptoticHadwiger.ConnectionCases
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {d : ℕ → Bool}

/-- Stop when the first vertex has a neighbour in the target set. -/
theorem Joined.first_neighbour (con : Joined G U) (bU : b ∈ U) (out : b ∉ T)
    (edge : ∃ v ∈ U, ∃ u ∈ T, G.Adj v u) :
    ∃ S ⊆ U, Joined G S ∧ b ∈ S ∧ Disjoint S T ∧
      ∃ t ∈ S, (∃ y ∈ T, G.Adj t y) ∧ ∀ v ∈ S, ∀ y ∈ T, G.Adj v y → v = t := by
  obtain ⟨A,p,ja,ba⟩ := component G (mem_sdiff.mpr ⟨bU,out⟩)
  have sub := p.1.trans sdiff_subset
  have hit : ∃ v ∈ A, ∃ u ∈ T, G.Adj v u := by
    rcases sub.ssubset_or_eq with lt|eq
    · obtain ⟨v,m,u,n,o,e⟩ := con.edge_out lt ja
      exact ⟨v,m,u,by_contra fun h => o (p.2 _ m _ (mem_sdiff.mpr ⟨n,h⟩) e),e⟩
    rwa [eq]
  obtain ⟨S,s,j,m,_,t,h,e,only⟩ := ja.first ba hit
  have dis : Disjoint S T := disjoint_left.mpr fun _ l => (mem_sdiff.mp (p.1 (s l))).2
  exact ⟨_,s.trans sub,j,m,dis,_,h,e,fun v k y l a => only v k ⟨y,l,a⟩⟩

theorem Proper.agree (p : Proper G S c) (q : Proper G S d) (con : Joined G S)
    (m : x ∈ S) (n : y ∈ S) (eq : c x = c y) : d x = d y := by
  have step (a) (ma : a ∈ S) (b) (mb : b ∈ S) (e : G.Adj a b) :
      (c a = c x ↔ d a = d x) → (c b = c x ↔ d b = d x) := by
    have u := p ma mb e
    have v := q ma mb e
    revert u v
    cases c a <;> cases c b <;> cases d a <;> cases d b <;>
      cases c x <;> cases d x <;> decide
  exact ((con.spread (P:=fun a => c a = c x ↔ d a = d x) m (by simp) step n).mp eq.symm).symm

/-- A prefix reaches the second path only at its last vertex.
Its even positions are anticomplete to the even positions of the second path. -/
theorem Growth.prefix_even (g : Growth G (S ∪ T) w hit r)
    (js : Joined G S) (jt : Joined G T) (del : Joined G (T.erase x) ∨ T = {x})
    (p : Proper G (S ∪ T.erase x) c) (q : Proper G T d) (dis : Disjoint S T)
    (bs : b ∈ S) (xt : x ∈ T) (mb : Marked hit (S ∪ T) b) (mx : Marked hit (S ∪ T) x)
    (only : ∀ u ∈ S, ∀ v ∈ T, G.Adj u v → u = a) :
    ∀ u ∈ S, c u = c b → ∀ v ∈ T, d v = d x → ¬G.Adj u v := by
  intro u m eu v n ev e
  have pc := p.mono (show S ⊆ S ∪ T.erase x from subset_union_left)
  have no : ¬G.Adj u x := by
    intro h
    have nx := disjoint_right.mp dis xt
    have col := pc.insert nx (k:=!(c u)) (by
      intro z l f
      rw [(only z l x xt f).trans (only u m x xt h).symm]
      cases c u <;> decide)
    have sub : insert x S ⊆ S ∪ T := insert_subset (mem_union_right _ xt) subset_union_left
    have a := g.same sub (js.add m h) col (mem_insert_of_mem bs) (mem_insert_self _ _) mb mx
    have bx : b ≠ x := fun t => nx (t ▸ bs)
    simp [withColour,bx,eu] at a
  have ne : v ≠ x := fun h => no (h ▸ e)
  have jt' := del.resolve_right fun eq => ne (mem_singleton.mp (eq ▸ n))
  have ct := p.mono (show T.erase x ⊆ S ∪ T.erase x from subset_union_right)
  obtain ⟨d',q',diff⟩ := q.choose_opposite x (c b)
  have dx : d' v = d' x := q.agree q' jt n xt ev
  have both := merge_colours pc q' dis (by
    intro z l y k h
    have zu := (only z l y k h).trans (only u m v n e).symm
    subst z
    have yt := mem_erase.mpr ⟨show y ≠ x from fun a => no (a ▸ h),k⟩
    have vt := mem_erase.mpr ⟨ne,n⟩
    have ve := p (mem_union_left _ m) (mem_union_right _ vt) e
    have ye := p (mem_union_left _ m) (mem_union_right _ yt) h
    have col : c v = c y := by
      revert ve ye
      cases c u <;> cases c v <;> cases c y <;> decide
    rw [← ct.agree (q'.mono (erase_subset _ _)) jt' vt yt col,dx,eu]
    exact diff.symm)
  have eq := g.same Subset.rfl (js.union_edge jt m n e) both
    (mem_union_left _ bs) (mem_union_right _ xt) mb mx
  simp only [paint,if_pos bs,if_neg (disjoint_right.mp dis xt)] at eq
  exact diff eq.symm
end
end AHC.Path
