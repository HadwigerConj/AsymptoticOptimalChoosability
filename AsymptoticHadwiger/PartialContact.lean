import AsymptoticHadwiger.InsertionSupply
import AsymptoticHadwiger.SelectWithLabel
import AsymptoticHadwiger.ReachedHeavy
import AsymptoticHadwiger.EndBounds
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


/-- Observation (a), in the orientation needed for the last end. -/
theorem EndSpace.last_attachment (s : EndSpace p d z δ L C P J k f n)
    (xc : x ∈ C) (out : x ∉ P) (sample : Sampled d p.q (z^120) (insert x P))
    (edge : d.G.Adj (f n) x) (priv : PrivateAt L P (f n) i) (hit : L i x)
    (touch : closeTo d.G (parity f n 1) x) :
    EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x := by
  have path := s.setup.first
  rw [← s.setup.rate] at path
  have no : ∀ t ∈ (P.erase (f n)).erase (f (n-1)), ¬d.G.Adj t x := by
    have r := path.reverse
    have c := r.only_first (s.setup.minimum x xc sample) (s.growth xc sample)
      (i:=i) (by simpa [reversePath] using edge) (by simpa [reversePath] using priv) hit
    simpa [reversePath] using c.1
  have odd (u) (m : u ∈ parity f n 1) : u ∈ P.erase (f n) := by
    obtain ⟨a,l,o,rfl⟩ := in_parity.mp m
    have even : n%2 = 0 := even_length (path.line.number path.growth path.len path.left path.right).toHyp
    exact mem_erase.mpr ⟨fun e => by have := path.line.inj _ l _ le_rfl e; omega,
      path.line.inside _ l⟩
  have eq (t) (m : t ∈ P.erase (f n)) (h : d.G.Adj t x) : t = f (n-1) :=
    by_contra fun n => no t (mem_erase.mpr ⟨n,m⟩) h
  obtain ⟨u,m,h⟩ := touch.resolve_left (fun b => out (mem_erase.mp (odd x b)).2)
  refine ⟨out,sample,⟨i,priv,hit⟩,fun t b => ⟨eq _ b,?_⟩⟩
  intro a
  rwa [a,← eq _ (odd _ m) h]

theorem EndSpace.partial_for (s : EndSpace p d z δ L C P J k f n)
    (part : OutsidePieces d C (parity f n 1) M pieces)
    (keep : ∀ x ∈ C, x ∉ M → EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x →
      x ∈ Y ∨ x ∈ H)
    (ins : CanInsert p d z (f n) Y P M pieces)
    (pr : PrivateAt L P (f n) i) (adj : d.G.Adj (f n) i)
    (miss : ∀ R ∈ reached d.G L P (f n) pieces (z^945), ¬AHC.Path.contact L R i) :
    AHC.Path.contact L H i := by
  have lab := s.setup.rules.active _ (s.setup.sub (s.setup.first.line.inside _ le_rfl)) i pr.1
  obtain ⟨x,o,t,h,y,u,m,r,g⟩ := ins i lab adj
  obtain ⟨c,cover⟩ := part.cover _ o m
  have hit := s.setup.rules.sees x c i lab h
  rcases cover with touch|⟨R,a,b⟩
  · exact ⟨x,(keep _ c m (s.last_attachment c u r t pr hit touch)).resolve_left y,hit⟩
  exact (miss R (mem_filter.mpr ⟨a,g R a b,x,b,i,pr,hit⟩) ⟨x,b,hit⟩).elim

end
end AHC.State.Sample
