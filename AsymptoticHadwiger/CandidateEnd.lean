import AsymptoticHadwiger.MovedConfiguration
import AsymptoticHadwiger.Connections
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable {w : ℕ}
  (a : PathPair p d y L P T W S f g n m x)
  (s : Configuration p d y δ L C P W S J f g n m x i)
  (test : TestBounds p y z) (ext : Extremal p F U d) (room : Room p)
  (app : ∀ l, RouteData p d y L C P W J f n x v i l →
    ∃ b, PrivateAt L P (f n) b ∧ ¬L b x ∧ ∀ t ∈ W, ¬L b t)
  (member : Substitute p d y L C S (f 0) v)
  (small : rounded p d v ≤ rounded p d (f 0))
include s test ext room app member small

theorem candidate :
    CoversAt L P (f 0) v ∧ profileLe L v (f 0) ∧ ¬d.G.Adj v x ∧
    (∀ t ∈ tailSet P f, ¬d.G.Adj v t) ∧ (∀ t ∈ W, ¬d.G.Adj v t) := by
  have info := s.info test ext room app member
  obtain ⟨l,m,k,e⟩ := s.missed test ext room
  obtain ⟨ad,edge,seen⟩ := member
  have far := (s.off_path test ext room ad edge k (seen l m)).1
  have ret := s.off_return app ad edge k (seen l m) e
  refine ⟨info.all,s.lighter (s.extra_growth test ext room ad) edge small,?_,
    fun t h r => far _ h r.symm,fun t h r => ret _ h r.symm⟩
  intro adj
  have ap := s.path.line.inside 0 (Nat.zero_le _)
  have b := ad.single_bound test ext room (erase_subset _ _) s.del ⟨_,s.pj ap,edge⟩
    (info.del adj) s.first s.ind0
  have u := s.gains.large
  unfold excess at b u
  linarith only [b,u,small,add_sum_erase S (rounded p d) s.js]

end PathPair
end
end AHC.State.Sample
