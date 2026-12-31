import AsymptoticHadwiger.SupplyMates

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

namespace EndSpace
variable (s : EndSpace p d z δ L C P J k f n)
include s

theorem growth (a : x ∈ C) (m : Sampled d p.q (z^120) (insert x P)) :
    Growth d.G (insert x P) (rounded p d) L (p.L-1) := by
  obtain ⟨F,U,_,vld⟩ := s.space
  have l := s.setup
  exact l.rules.effective_growth s.tests vld s.room (by linarith only [l.rate,l.pos])
    m (insert_subset a l.sub) l.pat l.safe ((card_insert_le _ _).trans l.small)

theorem adjacent (supply : MateSupply p d L C z)
    (a : x ∈ C) (out : x ∉ P) (m : Sampled d p.q (z^120) (insert x P))
    (share : SharesAt L P (f n) x)
    (attach : ∀ t ∈ P.erase (f n), d.G.Adj t x ↔ t = f (n-1)) :
    d.G.Adj (f n) x := by
  obtain ⟨F,U,_,vld⟩ := s.space
  have path := s.setup.first
  obtain ⟨v,u,mates⟩ := s.mates supply (path.line.inside n le_rfl)
    (path.line.inside 0 (Nat.zero_le _)) m
  rw [← s.setup.rate] at path
  exact path.adjacent_right s.tests vld s.room s.setup.rules (s.growth a m)
    out mates share attach

theorem adjacent_first (supply : MateSupply p d L C z)
    (a : x ∈ C) (out : x ∉ P) (m : Sampled d p.q (z^120) (insert x P))
    (full : FullAt d.G L P (f 0) (f 1) x) :
    d.G.Adj (f 0) x := by
  obtain ⟨F,U,_,vld⟩ := s.space
  have path := s.setup.first
  obtain ⟨v,u,mates⟩ := s.mates supply (path.line.inside 0 (Nat.zero_le _))
    (path.line.inside n le_rfl) m
  obtain ⟨j,h,r⟩ := path.left
  have m' : PrivateAt L P (f 0) j := ⟨h,r⟩
  rw [← s.setup.rate] at path
  exact path.adjacent_left s.tests vld s.room s.setup.rules (s.growth a m)
    out mates ⟨j,m',full.1 _ m'⟩ full.2

theorem compare (supply : MateSupply p d L C z)
    (sub : B ⊆ C) (fixed : insert x P ⊆ B) (m : Sampled d p.q (z^120) B)
    (out : x ∉ P) (attach : ∀ t ∈ P.erase (f n), d.G.Adj t x ↔ t = f (n-1))
    (miss : ¬CoversAt L P (f n) x) (priv : PrivateAt L P (f n) i)
    (sees : L i x) (safe : ∀ t ∈ B, t ∉ exceptional d p.q (z^120) i)
    (rep : h ∈ J) (start : PrivateAt L P (f 0) h)
    (good : x ∉ exceptions d p.q (z^120) P) :
    Comparison p d (z^120) δ L C P B J k f n x i h := by
  have xc := sub (fixed (mem_insert_self _ _))
  have e := s.adjacent supply xc out (m.mono fixed) ⟨i,priv,sees⟩ attach
  unfold CoversAt at miss
  push Not at miss
  refine ⟨s.setup,s.size,sub,fixed,m,out,attach,e,?_,miss,priv,sees,safe,rep,start,good⟩
  obtain ⟨j,k,t⟩ := miss
  intro l r
  by_contra no
  exact (s.growth xc (m.mono fixed)).different_profiles
    (mem_insert_of_mem (s.setup.first.line.inside n le_rfl)) (mem_insert_self _ _)
    k.1 t r no e

end EndSpace
end
end AHC.State.Sample
