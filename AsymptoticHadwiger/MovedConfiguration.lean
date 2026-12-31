import AsymptoticHadwiger.RelocatedPath
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace Relocation
variable {w : ℕ}
  (a : PathPair p d y L P T W S f g n m x)
  (b : Relocation p d y L C P W S f n x v w)
include a b

/-- Construction of the data for Section 10, including the joint
sample used in Lemma 21. -/
theorem configuration
    (s : PathPair.Configuration p d y δ L C P W S J f g n m x i)
    (test : TestBounds p y z) (ext : Extremal p F U d) (room : Room p)
    (size : S.card + 2 + ⌈1+1/((p.L-1)-1)⌉₊ ≤ ⌈6/δ⌉₊) :
    Nonempty (MovedPath p d y δ L C P S (newSet P W f x v w) (f 0) v x J) ∧
      Sampled d p.q y (S ∪ newSet P W f x v w) := by
  have e := s.setup
  have bound := (Nat.add_le_add_right (Relocation.size (v:=v) (w:=w) a) _).trans size
  have sample := joint a b
  have sub := inside a b
  have gr := e.rules.effective_growth test ext room (by linarith only [e.rate,e.pos])
    (sample.mono subset_union_right) sub e.pat e.safe ((Nat.le_add_right _ _).trans bound)
  have p' := pair a b e.rules gr
  have t := a.ends.right
  have edge := (s.attach _ (mem_erase.mpr ⟨t.2.2.1.ne.symm,t.2.1⟩)).mpr rfl
  have seen : L i x := (s.cover i s.priv).resolve_right fun h => by
    obtain ⟨r,m,l⟩ := h
    exact s.miss _ (mem_erase.mp m).2 l
  have low := a.move_low p' (a.low s.priv seen edge) s.gains.max_lt
  have away : W ⊆ S.erase (f 0) := fun _ m =>
    mem_erase.mpr ⟨fun t => disjoint_left.mp a.pw a.ap (t ▸ m),a.ws m⟩
  exact ⟨p'.moved low e sub bound (clean a b)
    (b.start.families a.path p'.path b.cover b.left) (evens a b) away,sample⟩

end Relocation
end
end AHC.State.Sample
