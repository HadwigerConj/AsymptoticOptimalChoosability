import AsymptoticHadwiger.ReachedPartition
import AsymptoticHadwiger.LinkNeighbours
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

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}

variable {a₀ b₀ l : ℕ}

/-- Half the weight on the enlarged interior bounds the odd positions.
This is the weaker form of the attachment estimate needed in Lemma 19. -/
theorem FirstPath.attachment_lower (path : FirstPath d q y L P f n w r)
    (gr : Growth d.G (insert x P) w L r) (out : x ∉ P)
    (priv : PrivateAt L P a₀ i) (seen : L i x)
    (endpt : a₀ = f 0 ∨ a₀ = f n)
    (touch : ∃ v ∈ (P.erase (f 0)).erase (f n), d.G.Adj v x) :
    (∑ t ∈ P, w t) + w (f 0) + w (f n) < 2 * (∑ t ∈ parity f n 0, w t) + w x := by
  obtain ⟨l,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  obtain ⟨v,m,e⟩ := touch
  let T := (P.erase (f 0)).erase (f n)
  have sub : T ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have jt := (l.right.remove_other l.diff.symm l.other).delete (l.left.delete l.joined)
  have odd : parity f n 1 ⊆ T := by
    intro y k
    obtain ⟨ne,h⟩ := mem_erase.mp (path.odd_inside.1 k)
    exact mem_erase.mpr ⟨ne,mem_erase.mpr ⟨fun r => path.odd_inside.2 (r ▸ k),h⟩⟩
  have gt := gr.restrict (insert_subset_insert x sub)
  have mx : Marked L (insert x T) x := by
    refine ⟨i,seen,fun t h v => (mem_insert.mp h).resolve_right fun k => ?_⟩
    have eq := priv.2 t (sub k) v
    exact endpt.elim (fun a => (mem_erase.mp (mem_erase.mp k).2).1 (eq.trans a))
      (fun a => (mem_erase.mp k).1 (eq.trans a))
  have h := gt.half Subset.rfl (jt.add m e) mx (mem_insert_self _ _)
    (odd.trans (subset_insert x _)) (parity_ind path.line _) (fun t => out (sub (odd t)))
  rw [sum_insert (fun t => out (sub t))] at h
  have z := parity_sides path.line path.eq
  have eq := sum_union (f:=w) z.disjoint
  rw [z.cover] at eq
  have b := add_sum_erase (P.erase (f 0)) w (mem_erase.mpr ⟨l.diff.symm,l.right.1⟩)
  unfold T at h
  linarith only [eq,b,add_sum_erase P w l.left.1,h]

theorem FirstPath.attachment_upper (path : FirstPath d q y L P f n w r)
    (gr : Growth d.G (insert x P) w L r) (out : x ∉ P)
    (ax : d.G.Adj a₀ x) (even : a₀ ∈ parity f n 0)
    (off : ∀ v ∈ (parity f n 0).erase a₀, ¬d.G.Adj v x)
    (priv : PrivateAt L P a₀ i) (miss : ¬L i x) :
    2 * (∑ t ∈ parity f n 0, w t) + w x < (∑ t ∈ P, w t) + 2*w a₀ := by
  let E := (parity f n 0).erase a₀
  have side := parity_sides path.line path.eq
  have ep : parity f n 0 ⊆ P := side.cover ▸ subset_union_left
  have sub : E ⊆ P := (erase_subset _ _).trans ep
  have ma : Marked L (insert x P) a₀ := ⟨i,priv.1,fun t m y =>
    priv.2 _ ((mem_insert.mp m).resolve_left fun e => miss (e ▸ y)) y⟩
  have ind : d.G.IsIndepSet ↑(insert x E) := by
    rw [← singleton_union]
    refine independent_across (by simp [SimpleGraph.IsIndepSet])
      (side.even.mono (show (↑E : Set ℕ) ⊆ ↑(parity f n 0) from erase_subset _ _)) ?_
    intro t m v b e
    obtain rfl := mem_singleton.mp m
    exact off v b e.symm
  have h := gr.half Subset.rfl (side.joined.add (ep even) ax) ma
    (mem_insert_of_mem (ep even)) (insert_subset_insert x sub) ind (by simp [E,ax.ne])
  rw [sum_insert (fun t => out (sub t)),sum_insert out] at h
  unfold E at h
  linarith only [h,add_sum_erase (parity f n 0) w even]

/-- Two mates chosen after adding x to the path, as in Section 6. -/
structure EndMates (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (C P : Names) (a b x v u : ℕ) : Prop where
  left : Additional p d y C (insert x P) v
  right : Additional p d y C (insert v (insert x P)) u
  av : d.G.Adj a v
  bu : d.G.Adj b u
  sameA : rounded p d v = rounded p d a
  sameB : rounded p d u = rounded p d b
  seesA : ∀ i, L i a → L i v
  seesB : ∀ i, L i b → L i u

theorem FirstPath.mate_upper (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (rules : ProfileRules p d y C L) (out : x ∉ P) (edge : d.G.Adj (f 1) x)
    (mates : EndMates p d y L C P (f 0) (f n) x v u)
    (off : ∀ t ∈ parity f n 0, ¬d.G.Adj t x) :
    2 * (∑ t ∈ parity f n 0, rounded p d t) + rounded p d x <
      (∑ t ∈ P, rounded p d t) + rounded p d (f 0) + rounded p d (f n) := by
  let T := insert u (insert v (insert x P))
  have a := path.line.inside 0 (Nat.zero_le _)
  have b := path.line.inside n le_rfl
  have side := parity_sides path.line path.eq
  have sub : P ⊆ T := (subset_insert x P).trans ((subset_insert v _).trans (subset_insert u _))
  have full (k) (m : k ∈ d.A) : ∃ t ∈ T, d.G.Adj t k := by
    by_cases h : ∃ t ∈ P, d.G.Adj t k
    · obtain ⟨t,r,e⟩ := h
      exact ⟨_,sub r,e⟩
    push Not at h
    have miss : k ∈ misses d P := ⟨m,h⟩
    obtain ⟨t,ht,g,_⟩ := path.private_miss miss
    rcases mem_insert.mp ht with rfl|r
    · exact ⟨_,mem_insert_of_mem (mem_insert_self _ _),
        mates.left.actual rules path (subset_insert _ _) miss (mates.seesA k g)⟩
    obtain rfl := mem_singleton.mp r
    exact ⟨_,mem_insert_self _ _,mates.right.actual rules path
      ((subset_insert _ _).trans (subset_insert _ _)) miss (mates.seesB k g)⟩
  have con := ((side.joined.add (path.line.inside 1 path.len) edge).add
    (mem_insert_of_mem a) mates.av).add (mem_insert_of_mem (mem_insert_of_mem b)) mates.bu
  have ep : parity f n 0 ⊆ P := side.cover ▸ subset_union_left
  have ind : d.G.IsIndepSet ↑(insert x (parity f n 0)) := by
    rw [← singleton_union]
    refine independent_across (by simp [SimpleGraph.IsIndepSet]) side.even ?_
    intro t m v b e
    obtain rfl := mem_singleton.mp m
    exact off v b e.symm
  have h := test.full vld room mates.right.sample con full
    (insert_subset (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (ep.trans sub)) ind
  rw [sum_insert (fun t => out (ep t)),sum_insert mates.right.out,sum_insert mates.left.out,
    sum_insert out,mates.sameA,mates.sameB] at h
  linarith only [h]

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


/-- A partial vertex at the last end forces that end to be heavier. -/
theorem heavier_end (gr : Growth d.G S (rounded p d) L (p.L-1)) :
    rounded p d (f 0) < rounded p d (f n) := by
  have path := s.path
  obtain ⟨leaf,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have m := mem_erase.mpr ⟨path.penultimate.2,leaf.right.2.1⟩
  have gj := gr.restrict (insert_subset s.js s.ps)
  have ij : L i j := (s.cover i s.priv).resolve_right
    (fun ⟨_,h,l⟩ => s.miss _ (mem_erase.mp h).2 l)
  have t := mem_erase.mpr ⟨path.penultimate.2,mem_erase.mpr ⟨leaf.other,leaf.right.2.1⟩⟩
  have lo := path.attachment_lower gj s.out s.priv ij (Or.inr rfl)
    ⟨_,t,(s.attach _ m).mpr rfl⟩
  have even : f n ∈ parity f n 0 :=
    in_parity.mpr ⟨n,le_rfl,even_length (path.line.number path.growth path.len
      path.left path.right).toHyp,rfl⟩
  have sides := parity_sides path.line path.eq
  have inside : parity f n 0 ⊆ P := sides.cover ▸ subset_union_left
  have off (v) (h : v ∈ (parity f n 0).erase (f n)) (e : d.G.Adj v j) : False := by
    obtain ⟨ne,vp⟩ := mem_erase.mp h
    have eq := (s.attach v (mem_erase.mpr ⟨ne,inside vp⟩)).mp e
    exact disjoint_left.mp sides.disjoint (eq ▸ vp) path.penultimate.1
  obtain ⟨q,pq,nq⟩ := s.part
  have hi := path.attachment_upper gj s.out s.edge even off pq nq
  linarith only [lo,hi]

theorem in_family (extra : Additional p d y C S x) (ax : d.G.Adj (f 0) x)
    (cover : ∀ l, PrivateAt L P (f 0) l → L l x) : Substitute p d y L C S (f 0) x := by
  refine ⟨extra,ax,fun k m => cover _ (s.label ?_)⟩
  exact ⟨m.1,fun t b => m.2 t (mem_erase.mp b).2⟩

/-- In the presence of a partial vertex at the last end, an attachment
at position one seeing a private label at the first end is a substitute. -/
theorem first_attachment {x₁ x₂ : ℕ}
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (extra : Additional p d y C S x)
    (mates : EndMates p d y L C P (f 0) (f n) x x₁ x₂)
    (priv : PrivateAt L P (f 0) l) (seen : L l x)
    (far : ∀ t ∈ (P.erase (f 0)).erase (f 1), ¬d.G.Adj t x)
    (edge : d.G.Adj (f 1) x) : Substitute p d y L C S (f 0) x := by
  have gr := s.extra_growth test vld room extra
  have gp := gr.restrict (insert_subset_insert x s.ps)
  have path := s.path
  obtain ⟨leaf,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have m := mem_erase.mpr ⟨leaf.inner,mem_erase.mpr ⟨leaf.left.2.2.1.ne.symm,leaf.left.2.1⟩⟩
  have out : x ∉ P := fun t => extra.out (s.ps t)
  have lo := path.attachment_lower gp out priv seen (Or.inl rfl) ⟨_,m,edge⟩
  have sides := parity_sides path.line path.eq
  have ep : parity f n 0 ⊆ P := sides.cover ▸ subset_union_left
  have first : f 1 ∈ parity f n 1 := in_parity.mpr ⟨1,path.len,by decide,rfl⟩
  have off (t) (b : t ∈ (parity f n 0).erase (f 0)) : ¬d.G.Adj t x := by
    obtain ⟨ne,u⟩ := mem_erase.mp b
    have diff : t ≠ f 1 := fun e => disjoint_left.mp sides.disjoint (e ▸ u) first
    exact far _ (mem_erase.mpr ⟨diff,mem_erase.mpr ⟨ne,ep u⟩⟩)
  have ax : d.G.Adj (f 0) x := by
    by_contra no
    apply lo.not_gt
    apply path.mate_upper test vld room s.setup.rules out edge mates
    intro t h e
    exact off _ (mem_erase.mpr ⟨fun a => no (a ▸ e),h⟩) e
  apply s.in_family extra ax
  intro k h
  by_contra miss
  have a : f 0 ∈ parity f n 0 := in_parity.mpr ⟨0,Nat.zero_le _,rfl,rfl⟩
  have hi := path.attachment_upper gp out ax a off h miss
  have ab := s.heavier_end (gr.restrict (subset_insert x S))
  linarith only [lo,hi,ab]

theorem partial_attachment (gr : Growth d.G (insert x S) (rounded p d) L (p.L-1))
    (extra : Additional p d y C S x) (priv : PrivateAt L P (f 0) l) (seen : L l x)
    (edge : d.G.Adj x j) :
    (∀ k, L k j → L k x) ∧ (d.G.Adj (f 0) x → Substitute p d y L C S (f 0) x) := by
  obtain ⟨leaf,_,_⟩ := s.path.line.ends s.path.eq s.path.len s.path.growth s.path.left s.path.right
  have nb : ¬L l j := fun h => leaf.diff.symm (priv.2 _ leaf.right.1 (s.inc _ h))
  have xv := mem_insert_self x S
  have sub := subset_insert x S
  have inc (k) (h : L k j) : L k x := by_contra fun e =>
    gr.different_profiles xv (sub s.js) seen nb h e edge
  have ij : L i j := (s.cover i s.priv).resolve_right
    (fun ⟨_,h,l⟩ => s.miss _ (mem_erase.mp h).2 l)
  have na : ¬L i (f 0) := fun h => leaf.diff (s.priv.2 _ leaf.left.1 h)
  refine ⟨inc,fun ax => s.in_family extra ax ?_⟩
  intro k h
  exact by_contra fun e => gr.different_profiles (sub (s.ps leaf.left.1)) xv
    h.1 e (inc i ij) na ax
end Designations
end
end AHC.State.Sample
