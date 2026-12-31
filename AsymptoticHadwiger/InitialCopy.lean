import AsymptoticHadwiger.AvailableRows
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



/-- From the first usable piece to the configuration needed for both
the row argument and the replacement of the first endpoint. -/
theorem BeyondEnd.initial {A Y H M : Names} {pieces : Finset Names}
    (b : BeyondEnd p d z δ L C P A W J ⌈6/δ⌉₊ f n pieces)
    (s : EndSpace p d z δ L C P J ⌈6/δ⌉₊ f n)
    (part : EndPartition p d z L C P A Y W H M pieces f n)
    (mn : MinimumOrder d p.q (z^120) L C P) (hs : δ ≤ 1/100)
    (supply : MateSupply p d L C z) (few : (2:ℝ)^(⌈6/δ⌉₊+⌈6/δ⌉₊) ≤ z) :
    ∃ G cost, ∃ c : ReturnCopy p d z δ L C J G cost, c.P = P ∧ c.f = f ∧ c.n = n := by
  obtain ⟨R,x,i,h,q,u,l,a⟩ := b.contact s part
  obtain ⟨T,g,m,r⟩ := a.return_line s
  obtain ⟨j,t,_⟩ := a.designations r s hs rfl supply few
  have e := a.pair r s hs rfl supply few
  let c : ReturnCopy p d z δ L C J (PathPair.best p d (insert x P ∪ T.erase (f n)) f g n m x)
      (PathPair.slack p d f g n m) :=
    ⟨P,T,T.erase (f n),insert x P ∪ T.erase (f n),f,g,n,m,x,j,e,t,rfl,rfl,a.capacity r hs,
      s,supply,mn⟩
  exact ⟨_,_,c,rfl,rfl,rfl⟩

end
end AHC.State.Sample
