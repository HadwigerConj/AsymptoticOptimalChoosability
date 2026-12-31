import AsymptoticHadwiger.LightestVertices
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)

theorem contain (hv : v ∈ c.family) (hw : w ∈ c.family)
    (adj : d.G.Adj v w) (le : rounded p d v ≤ rounded p d w) : profileLe L v w := by
  obtain ⟨_,_,_,ext⟩ := c.space.space
  have a := (c.mem_family.mp hv).1
  have b := (c.mem_family.mp hw).1
  have s := c.config.setup
  have size : (insert v (insert w c.S)).card ≤ ⌈6/δ⌉₊ :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans
      ((Nat.add_le_add_left (by decide : 1 + 1 ≤ 3) _).trans c.width))
  have gr := s.rules.effective_growth c.space.tests ext c.space.room
    (by linarith only [s.rate,s.pos]) (a.sample.pair b.sample adj)
    (insert_subset a.inside (insert_subset b.inside c.config.inside)) s.pat s.safe size
  intro i hi
  by_contra h
  have mw : w ∈ insert v (insert w c.S) := mem_insert_of_mem (mem_insert_self _ _)
  exact (le.trans (le_mul_of_one_le_left (gr.positive w mw).le c.designated.gains.factor.le)).not_gt
    (gr.heavier mw (mem_insert_self _ _) adj.symm h hi)

/-- Pair all but the lightest vertices and the nonneighbours of the candidate. -/
theorem paired (a : c.Control U) (sub : T ⊆ c.family)
    (order : ∀ v ∈ T, ∀ w ∈ c.family \ T, rounded p d v ≤ rounded p d w)
    (hv : v ∈ T) :
    ((profile d L v).card:ℝ) + c.family.card/2 ≤ p.t + z^950 + (T.card+z^300)/2 := by
  let E := nonadj d.G c.family v
  let D := (c.family \ T) \ E
  have b : D ⊆ c.family := (sdiff_subset.trans sdiff_subset)
  have seen (w) (m : w ∈ D) (i) (h : i ∈ profile d L v) : L i w := by
    obtain ⟨x,y⟩ := mem_sdiff.mp m
    have e : d.G.Adj v w := by_contra fun n => y (mem_filter.mpr ⟨b m,n⟩)
    exact c.contain (sub hv) (b m) e (order _ hv _ x) i (mem_filter.mp h).2
  have bd := (a.family.2.2.2.2 D b (profile d L v) (filter_subset _ _) seen).1.1
  have few : (E.card:ℝ) ≤ z^300 := a.family.2.2.2.1 v (sub hv)
  unfold D at bd
  linarith only [bd,few,diff_le c.family T,diff_le (c.family \ T) E]

end ReturnCopy
end
end AHC.State.Sample
