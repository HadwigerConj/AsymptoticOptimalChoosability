import AsymptoticHadwiger.OrderTests

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}

/-- A consists of the sampled members of the full family at the
first end. The largest choices at the last and first ends are u and b. -/
structure EndChoices (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (P B A : Names) (J K : Set ℕ) (f : ℕ → ℕ) (n x h u b : ℕ) : Prop where
  sub : A ⊆ B
  full : ∀ v ∈ A, FullAt d.G L P (f 0) (f 1) v
  left : ∀ v ∈ A, d.G.Adj (f 0) v
  out : ∀ v ∈ A, v ∉ insert x P
  safe : ∀ v ∈ A, v ∉ exceptions d p.q y P
  clique : ∀ v ∈ A, ∀ w ∈ A, v = w ∨ d.G.Adj v w
  top : A.Nonempty → b ∈ A
  large : ∀ v ∈ A, ∀ j, L j v → L j b
  mem : u ∈ B
  edge : reaches d.G u (parity f n 1)
  missed : ¬L h u
  avoids : ∀ j ∈ K, ¬L j u
  labels : K ⊆ J
  /-- If a member of A sees a chosen label, case (i) applies. -/
  pair : ∀ v ∈ A, ∀ q ∈ K, L q v → ∀ j, PrivateAt L P (f n) j →
    (L j x ∨ L j v) ∧ (L j u ∨ L j v)
  /-- A missed representative belongs to the set in case (ii). -/
  include_miss : ∀ j ∈ J, PrivateAt L P (f n) j → ¬L j u → ¬L j b → j ∈ K

namespace Comparison
variable (c : Comparison p d y δ L C P B J k f n x i h)
include c

theorem includes (t : OrderTests p d y δ z k)
    (m : EndChoices p d y L P B A J K f n x h u b)
    (va : v ∈ A) (pr : PrivateAt L P (f n) q) (hit : L q v) :
    ∀ j, L j (f 0) → L j v := by
  obtain ⟨F,U,vld⟩ := t.extremal
  have l := c.setup
  have small : insert v P ⊆ B :=
    insert_subset (m.sub va) ((subset_insert x P).trans c.fixed)
  have g := l.rules.effective_growth t.bounds vld t.room (by linarith only [l.rate,l.pos])
    (c.sample.mono small) (small.trans c.sub) l.pat l.safe ((card_insert_le _ _).trans l.small)
  have path := l.first
  obtain ⟨e,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  intro j first
  by_contra no
  exact g.different_profiles (mem_insert_of_mem e.left.1) (mem_insert_self _ _)
    first no hit (fun h => e.diff (pr.2 _ e.left.1 h)) (m.left _ va)

theorem small_if_hit (t : OrderTests p d y δ z k)
    (m : EndChoices p d y L P B A J K f n x h u b)
    (va : v ∈ A) (pr : PrivateAt L P (f n) q) (qk : q ∈ K) (hit : L q v) :
    rounded p d v ≤ 2*rounded p d (f 0) := by
  obtain ⟨F,U,vld⟩ := t.extremal
  exact (c.light t.bounds vld t.room (m.sub va) (m.out _ va) (m.left _ va)
    (c.includes t m va pr hit) (m.safe _ va)
    (fun j h => (m.pair _ va q qk hit j h).1)).le

theorem classify (t : OrderTests p d y δ z k)
    (m : EndChoices p d y L P B A J K f n x h u b)
    (s : FinalSample p d y L P B S J (f n) x i h q) (qk : q ∈ K)
    (a : RetainedGate p d y L P B S A f n x v q) :
    ¬L q v ∧ L h v ∧ L i v ∧ v ∈ A := by
  obtain ⟨F,U,vld⟩ := t.extremal
  have no : ¬L q v := by
    intro hit
    have va := c.at_left t a (a.shares hit) ⟨_,s.priv,hit⟩
    have data := c.data t.bounds vld t.room s a.toGateway (m.left _ va)
      ((m.full _ va).1 _ c.start)
    obtain ⟨j,pr,first,last⟩ := (t.routes c.setup data).2
    exact (m.pair _ va _ qk hit j pr).1.elim first last
  obtain ⟨hv,iv⟩ := (c.entrance s).sees_both (c.growth t.bounds vld t.room)
    a.mem (c.odd a.odd) a.link no
  exact ⟨no,hv,iv,c.at_left t a ⟨_,c.start,hv⟩ ⟨_,c.priv,iv⟩⟩

end Comparison
end
end AHC.State.Sample
