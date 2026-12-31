import AsymptoticHadwiger.AdjacentEnds

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

/-- The minimum order is taken among sampled connected sets in C
that meet every active label. -/
def MinimumOrder (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop) (C P : Names) :=
  ∀ T ⊆ C, Sampled d q y T → Joined d.G T →
    AHC.Path.Meets L (↑d.A) T → P.card ≤ T.card

theorem EndSpace.attach_top (s : EndSpace p d z δ L C P J k f n)
    (mn : MinimumOrder d p.q (z^120) L C P)
    (a : LeftFamily p d (z^120) L P A f n) (ac : A ⊆ C) (va : v ∈ A)
    (w : PartialProfiles d z L C P W f n) (uw : u ∈ W)
    (m : Sampled d p.q (z^120) (insert u (insert v P)))
    (pair : pairCovers L P (f n) u v) :
    ∀ t ∈ P.erase (f n), d.G.Adj t u ↔ t = f (n-1) := by
  obtain ⟨F,U,_,vld⟩ := s.space
  have sub := insert_subset (w.sub uw) (insert_subset (ac va) s.setup.sub)
  have l := s.setup
  have g := l.rules.effective_growth s.tests vld s.room (by linarith only [l.pos,l.rate])
    m sub l.pat l.safe ((card_insert_le _ _).trans
      ((Nat.add_le_add_right (card_insert_le _ _) 1).trans s.size))
  exact l.first.paired_attachment g (a.full _ va) (a.left _ va) (w.odd _ uw)
    (w.shares _ uw) (w.misses _ uw) (w.partialEnd _ uw) pair
    (fun T t => mn T (t.trans sub) (m.mono t))

theorem EndSpace.left_family (s : EndSpace p d z δ L C P J k f n)
    (supply : MateSupply p d L C z) (many : ManyCopies L A (z^900))
    (ac : A ⊆ C) (dis : Disjoint P A)
    (full : ∀ v ∈ A, FullAt d.G L P (f 0) (f 1) v)
    (samp : ∀ v ∈ A, Sampled d p.q (z^120) (insert v P))
    (cl : ∀ v ∈ A, ∀ w ∈ A, Sampled d p.q (z^120) (insert v (insert w P)) →
      v = w ∨ d.G.Adj v w) :
    LeftFamily p d (z^120) L P A f n :=
  ⟨full,dis,fun v m => s.adjacent_first supply (ac m) (disjoint_right.mp dis m)
    (samp v m) (full v m),cl,s.chain many ac cl⟩

end
end AHC.State.Sample
