import AsymptoticHadwiger.ContactPair
import AsymptoticHadwiger.Designations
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
/-- The two designations and the odd test of Section 8, on the same
sample, with a representative for the private label at the last end. -/
abbrev Configuration (p : Params) (d : Data) (y δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P W S : Names) (J : Set ℕ) (f g : ℕ → ℕ) (n m x j : ℕ) :=
  Designations p d y δ L C P W S J f n j x (g m)
    (evenBoth f g n m) (evenOdd f g n m x) (oddBoth f g n m)
    (extra p d g m) (slack p d f g n m) (mid p d f n)
    (omegaVal p d f g n m) (best p d S f g n m x)

theorem configuration (s : EndSpace p d z δ L C P J ⌈6/δ⌉₊ f n)
    (size : S.card + 1 ≤ ⌈6/δ⌉₊)
    (sub : S ⊆ C) (samp : Sampled d p.q (z^120) S)
    (attach : ∀ u ∈ P.erase (f n), d.G.Adj u x ↔ u = f (n-1))
    (inc : ∀ l, L l x → L l (f n))
    (priv : PrivateAt L P (f n) i) (seen : L i x) (away : ∀ t ∈ W, ¬L i t)
    (safe : ∀ t ∈ insert x W, t ∉ exceptions d p.q (z^120) P)
    (supply : MateSupply p d L C z) (few : (2:ℝ)^S.card ≤ z) :
    ∃ j, Configuration p d (z^120) δ L C P W S J f g n m x j ∧ L j x := by
  have e := s.setup
  obtain ⟨F,U,space,ext⟩ := s.space
  obtain ⟨j,o⟩ := e.pat.copy S sub ((Nat.le_add_right _ _).trans size) i
    (e.rules.active _ (sub a.xs) _ seen)
  have b := a.ends.right
  have adj := (attach _ (mem_erase.mpr ⟨b.2.2.1.ne.symm,b.2.1⟩)).mpr rfl
  have low := a.low priv seen adj
  have clean : ∀ t ∈ insert x W, t ∉ exceptions d p.q (z^120) {f 0,f n} := by
    intro t m l
    obtain ⟨u,v,w⟩ := mem_biUnion.mp l
    have endpts : ({f 0,f n} : Names) ⊆ P := insert_subset a.ap (singleton_subset_iff.mpr a.bp)
    exact safe t m (mem_biUnion.mpr ⟨_,endpts v,w⟩)
  have high := a.best_bound s.tests s.room space ext e.rules sub samp clean low supply few
  refine ⟨j.val,⟨e,size,a.all,sub,samp,a.uw,a.dis,a.out,attach,a.edge,inc,a.miss,j.property,
    ⟨(o _ (a.ps a.bp)).mpr priv.1,fun u h t => priv.2 _ h ((o _ (a.ps h)).mp t)⟩,
    fun u m h => away _ m ((o _ (a.ws m)).mp h),a.con,a.link,a.off,safe,
    fun _ h => a.covers low h,a.conn,a.del,a.drop,a.both,a.first,a.second,a.odd,a.at0,a.at1,
    a.even0,a.even1,a.odd2,a.ind0,a.ind1,a.ind2,rfl,a.estimates low high,a.evenGain,
    a.oddGain,a.bothGain⟩,(o _ a.xs).mpr seen⟩

end PathPair
end
end AHC.State.Sample
