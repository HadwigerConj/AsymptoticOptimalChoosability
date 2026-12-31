import AsymptoticHadwiger.PairSlacks
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable (a : PathPair p d y L P T W S f g n m x)
include a

def best (p : Params) (d : Data) (S : Names) (f g : ℕ → ℕ) (n m x : ℕ) :=
  max (excess p d S (evenBoth f g n m)) (excess p d (S.erase (g m)) (evenOdd f g n m x))

variable (low : (p.L-1)*mid p d f n < rounded p d x)
include low

theorem tests :
    GainTests (p.L-1) (rounded p d (f 0)) (rounded p d (f n)) (diff p d f n)
      (mid p d f n) (rounded p d x) (internal p d g m) (rounded p d (g m))
      (wt p d (parity g m 1)) (extra p d g m) (omegaVal p d f g n m)
      (excess p d S (evenBoth f g n m)) (excess p d (S.erase (g m)) (evenOdd f g n m x)) := by
  have b : PathTotals (p.L-1) (rounded p d (f n)) (rounded p d (g m))
      (internal p d g m) (wt p d (parity g m 1)) := by
    rw [internal,a.start]
    exact a.lastTotals
  have t := a.firstTotals
  obtain ⟨cp,cm,_⟩ := t.bounds (c:=diff p d f n) rfl a.eqMid
  refine ⟨t.factor,t.first,t.last,b.internal,b.last,b.odd,cp,cm,low,a.partialBound,
    a.eqOmega,a.omegaPos,b.fromLast,?_,rfl,?_,a.firstGain,a.secondGain⟩
  · rw [add_comm (internal p d g m)]
    exact b.dropFirst
  have h := a.leftBound
  rw [a.leftGain,slack] at h
  linarith only [h]

theorem covers (priv : PrivateAt L P (f n) i) : L i x ∨ ∃ v ∈ W.erase (g m), L i v := by
  rcases a.cover (a.tests low).after_deletion priv with e|⟨v,t,e⟩
  · exact .inl e
  exact .inr ⟨v,a.ow t,e⟩

theorem estimates (h : best p d S f g n m x < rounded p d (f 0)) :
    SubstituteBounds (p.L-1) (rounded p d (f 0)) (excess p d S (evenBoth f g n m))
      (extra p d g m) (slack p d f g n m) (best p d S f g n m x)
      (mid p d f n) (omegaVal p d f g n m) (rounded p d x) :=
  (a.tests low).substitute h

end PathPair
end
end AHC.State.Sample
