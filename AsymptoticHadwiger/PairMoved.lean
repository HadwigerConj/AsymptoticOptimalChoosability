import AsymptoticHadwiger.PairTransfer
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

/-- Use the two tests at the new endpoint. No mate or upper bound on
the new gains is needed. -/
theorem moved {P' S' : Names} {g' : ℕ → ℕ} {n' : ℕ}
    (low : (p.L-1)*mid p d f n < rounded p d x)
    (setup : LightSetup p d y δ L C P' J ⌈6/δ⌉₊ g' n')
    (sub : S ⊆ C) (size : S.card + ⌈1+1/((p.L-1)-1)⌉₊ ≤ ⌈6/δ⌉₊)
    (safe : ∀ t ∈ insert x W, t ∉ exceptions d p.q y {f 0,f n})
    (fam : ∀ l, PrivateAt L P (f 0) l ↔ PrivateAt L P' v l)
    (ev : (parity f n 0).erase (f 0) ⊆ S'.erase v) (away : W ⊆ S'.erase v) :
    Nonempty (MovedPath p d y δ L C P' S' S v (f 0) x J) := by
  have h := a.new_end low setup.rules setup.pat setup.safe sub size safe
  have t := a.tests low
  refine ⟨⟨P,f,n,evenBoth f g n m,evenOdd f g n m x,S.erase (g m),slack p d f g n m,
    extra p d g m,h,setup.rate,a.path,rfl,a.ps,?_,ev,erase_subset _ _,a.drop,
    a.second a.at1,a.second,a.ind1,fam,fun _ b => a.missed low setup.rules sub safe b,
    a.evenGain,t.first_bound.1,t.positive_half⟩⟩
  intro u m
  obtain ⟨ne,b⟩ := mem_erase.mp m
  exact (mem_union.mp (a.even0 b)).elim (fun r => ev (mem_erase.mpr ⟨ne,r⟩)) (fun r => away r)

end PathPair
end
end AHC.State.Sample
