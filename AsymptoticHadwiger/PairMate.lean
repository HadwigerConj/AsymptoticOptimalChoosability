import AsymptoticHadwiger.PairMisses
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable (a : PathPair p d (z^120) L P T W S f g n m x)
include a

theorem best_bound (test : TestBounds p (z^120) z) (room : Room p)
    (space : SamplingSpace p U z) (ext : Extremal p F U d)
    (prof : ProfileRules p d (z^120) C L) (sub : S ⊆ C)
    (samp : Sampled d p.q (z^120) S)
    (safe : ∀ t ∈ insert x W, t ∉ exceptions d p.q (z^120) {f 0,f n})
    (low : (p.L-1)*mid p d f n < rounded p d x)
    (supply : MateSupply p d L C z) (few : (2:ℝ)^S.card ≤ z) :
    best p d S f g n m x < rounded p d (f 0) := by
  obtain ⟨Z,inside,high,ok⟩ := supply _ (sub (a.ps a.ap))
  have empty : ((∅ : Names).card:ℝ) ≤ z^800 := by simp; positivity
  obtain ⟨v,b,_,ad⟩ := space.additional ext samp few inside prof.sub high empty
  obtain ⟨edge,eq,inc⟩ := ok v b
  have bound (R I : Names) (rt : R ⊆ S) (s : S.erase (g m) ⊆ R)
      (con : Joined d.G R) (ir : I ⊆ R) (ind : d.G.IsIndepSet ↑I) :
      excess p d R I < rounded p d (f 0) := by
    have seen (j) (m : j ∈ misses d R) : L j v :=
      inc j (a.missed low prof sub safe (i:=j) ⟨m.1,fun t e => m.2 _ (s e)⟩).1
    have pr := a.after.trans s
    have h := test.full_factor ext room (ad.sample.mono (insert_subset_insert v rt))
      (con.add (pr a.ap) edge) (ad.full prof a.path pr rt seen)
      (ir.trans (subset_insert _ _)) ind
    rw [sum_insert (fun w => ad.out (rt w)),eq,show 1+(p.L-1)=p.L by ring] at h
    exact sub_lt_iff_lt_add.mpr h
  exact max_lt (bound _ _ Subset.rfl (erase_subset _ _) a.conn
    (a.first.trans (erase_subset _ _)) a.ind0)
    (bound _ _ (erase_subset _ _) Subset.rfl a.drop a.second a.ind1)

end PathPair
end
end AHC.State.Sample
