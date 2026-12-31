import AsymptoticHadwiger.Route
import AsymptoticHadwiger.MissedRepresentative
import AsymptoticHadwiger.CoverByOnePiece

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}

/-- The partial vertex x at f n, the label i and the representative h
at f 0 are fixed for all samples in B. -/
structure Comparison (p : Params) (d : Data) (y δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P B : Names) (J : Set ℕ) (k : ℕ) (f : ℕ → ℕ) (n x i h : ℕ) : Prop where
  setup : LightSetup p d y δ L C P J k f n
  capacity : P.card + 2 ≤ k
  sub : B ⊆ C
  fixed : insert x P ⊆ B
  sample : Sampled d p.q y B
  out : x ∉ P
  attach : ∀ u ∈ P.erase (f n), d.G.Adj u x ↔ u = f (n-1)
  bx : d.G.Adj (f n) x
  inc : ∀ a, L a x → L a (f n)
  partialEnd : ∃ a, PrivateAt L P (f n) a ∧ ¬L a x
  priv : PrivateAt L P (f n) i
  sees : L i x
  safe : ∀ t ∈ B, t ∉ exceptional d p.q y i
  rep : h ∈ J
  start : PrivateAt L P (f 0) h
  good : x ∉ exceptions d p.q y P

namespace Comparison
variable (c : Comparison p d y δ L C P B J k f n x i h)
include c

theorem growth (test : TestBounds p y z) (vld : Extremal p F U d)
    (room : Room p) :
    Growth d.G B (rounded p d) (restricted L (insert i J)) (p.L-1) := by
  have l := c.setup
  have lab := l.rules.active _ (l.sub (l.first.line.inside n le_rfl)) i c.priv.1
  exact l.rules.extra test vld room (by linarith only [l.rate,l.pos])
    c.sample c.sub l.pat l.safe lab c.safe

theorem light (test : TestBounds p y z) (vld : Extremal p F U d)
    (room : Room p) (vb : v ∈ B) (fresh : v ∉ insert x P) (av : d.G.Adj (f 0) v)
    (inc : ∀ a, L a (f 0) → L a v) (safe : v ∉ exceptions d p.q y P)
    (cover : ∀ a, PrivateAt L P (f n) a → L a x ∨ L a v) :
    rounded p d v < 2*rounded p d (f 0) := by
  have l := c.setup
  have path := l.first
  have g := l.rules.effective_growth test vld room (by linarith only [l.rate,l.pos])
    (c.sample.mono c.fixed) (c.fixed.trans c.sub) l.pat l.safe
    ((card_insert_le _ _).trans l.small)
  have small : insert v P ⊆ B :=
    insert_subset vb ((subset_insert x P).trans c.fixed)
  have mn := l.minimum v (c.sub vb) (c.sample.mono small)
  have no := path.no_even_contact mn inc
  obtain ⟨ends,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have e := parity_sides path.line path.eq
  have par : n%2 = 0 := even_length (path.line.number path.growth path.len path.left path.right).toHyp
  have be : f n ∈ parity f n 0 := in_parity.mpr ⟨n,le_rfl,par,rfl⟩
  have off (u) (m : u ∈ (parity f n 0).erase (f n)) (edge : d.G.Adj u x) : False := by
    have sub : parity f n 0 ⊆ P := e.cover ▸ subset_union_left
    obtain ⟨ne,b⟩ := mem_erase.mp m
    have eq := (c.attach _ (mem_erase.mpr ⟨ne,sub b⟩)).mp edge
    exact e.even be b ne.symm (eq.symm ▸ ends.right.2.2.1)
  obtain ⟨a,pr,miss⟩ := c.partialEnd
  refine g.light_neighbour e.joined (ends.right.delete e.joined)
    (in_parity.mpr ⟨0,Nat.zero_le _,rfl,rfl⟩) be ends.diff
    e.cover e.disjoint e.even e.odd path.left pr miss c.out c.bx fresh off no ?_
  have t : ({x,v} : Names) ⊆ B :=
    insert_subset (c.fixed (mem_insert_self _ _)) (singleton_subset_iff.mpr vb)
  have meet : AHC.Path.Meets (restricted L (insert i J))
      (privateFamily L P (f n) (insert i J)) {x,v} := by
    intro j m
    rcases cover j.val m with f|f
    · exact ⟨x,by simp,f⟩
    exact ⟨v,by simp,f⟩
  have full := path.return_full l.rules l.pat l.sub (t.trans c.sub)
    ((Nat.add_le_add_left (show ({x,v} : Names).card ≤ 2 from card_le_two) _).trans c.capacity) meet
    (show v ∈ ({x,v} : Names) by simp) inc (by
      intro u m
      simp at m
      rcases m with rfl|rfl
      · exact c.good
      exact safe)
  rw [union_insert,union_singleton,insert_comm] at full
  have con := (e.joined.add ends.right.1 c.bx).add (mem_insert_of_mem ends.left.1) av
  exact fun _ => test.full vld room (c.sample.mono (insert_subset vb c.fixed)) con full

end Comparison
end
end AHC.State.Sample
