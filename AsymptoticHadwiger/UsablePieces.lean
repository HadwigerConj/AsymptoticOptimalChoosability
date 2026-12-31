import AsymptoticHadwiger.ForcePartial
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}


/-- For the argument in Section 8 we only need one such neighbour,
sampled with P and the partial vertex x. -/
structure Entry (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (P R : Names) (b x i q v : ℕ) : Prop where
  mem : v ∈ R
  fresh : v ∉ insert x P
  edge : d.G.Adj b v
  hit : L q v
  actual : d.G.Adj v q
  clean : v ∉ blockedAt d p.q (z^120) P i
  sample : Sampled d p.q (z^120) (insert v (insert x P))

def usablePieces (p : Params) (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (P : Names) (b x i : ℕ) (K : Set ℕ) (pieces : Finset Names) :=
  (reached d.G L P b pieces (z^945)).filter fun R =>
    ∃ j ∈ K, ∃ v, Entry p d z L P R b x i j v

theorem EndSelection.entry (s : EndSpace p d z δ L C P J k f n)
    (e : EndSelection p d z δ L C P B A W J k f n x i h u b)
    (part : OutsidePieces d C (parity f n 1) M pieces)
    (keep : ∀ x ∈ C, x ∉ M → EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x →
      x ∈ Y ∨ x ∈ W)
    (ins : CanInsert p d z (f n) Y (insert x P)
      (M ∪ blockedAt d p.q (z^120) P i) pieces)
    (chosen : q ∈ chosenLabels L P A J (f n) u) :
    ∃ R ∈ reached d.G L P (f n) pieces (z^945),
      ∃ v, Entry p d z L P R (f n) x i q v := by
  have pr := chosen.2.1
  have bc := s.setup.sub (s.setup.first.line.inside n le_rfl)
  have lab := s.setup.pat.active chosen.1
  have adj := s.setup.rules.actual _ bc q pr.1 (s.setup.safe q chosen.1 _ bc)
  obtain ⟨v,o,t,h,y,out,clean,r,g⟩ := ins q lab adj
  have m : v ∉ M := fun a => clean (mem_union_left _ a)
  obtain ⟨c,cover⟩ := part.cover _ o m
  have hit := s.setup.rules.sees v c q lab h
  rcases cover with touch|⟨R,a,vR⟩
  · have extra := r.mono (insert_subset_insert v (subset_insert _ _))
    have z := s.last_attachment c (fun u => out (mem_insert_of_mem u)) extra t pr hit touch
    exact (e.largest.none ((keep _ c m z).resolve_left y) chosen hit).elim
  exact ⟨R,mem_filter.mpr ⟨a,g R a vR,v,vR,q,pr,hit⟩,v,vR,out,t,hit,h,
    fun x => clean (mem_union_right _ x),r⟩

theorem Entry.included (m : Entry p d z L P R (f n) x i q v)
    (s : EndSpace p d z δ L C P J k f n) (sub : R ⊆ C)
    (priv : PrivateAt L P (f n) i) (miss : ¬AHC.Path.contact L R i) :
    profileLe L v (f n) := by
  have g := s.growth (sub m.mem) (m.sample.mono (insert_subset_insert v (subset_insert _ _)))
  intro l b
  by_contra no
  exact g.different_profiles (mem_insert_of_mem (s.setup.first.line.inside n le_rfl))
    (mem_insert_self _ _) priv.1 (fun a => miss ⟨v,m.mem,a⟩) b no m.edge

end
end AHC.State.Sample
