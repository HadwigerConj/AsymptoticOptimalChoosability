import AsymptoticHadwiger.TwoDomains
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}



theorem ProfileRules.not_single (a : ProfileRules p d (z^120) C L)
    (space : SamplingSpace p U z) (ext : Extremal p F U d) (test : TestBounds p (z^120) z)
    (room : Room p) (mates : MateSupply p d L C z)
    (sub : S ⊆ C) (sample : Sampled d p.q (z^120) S) (full : Path.Meets L ↑d.A S) :
    S.card ≠ 1 := by
  intro one
  obtain ⟨v,rfl⟩ := card_eq_one.mp one
  have vc := sub (mem_singleton_self _)
  obtain ⟨W,wc,large,data⟩ := mates v vc
  have few : (2:ℝ)^({v} : Names).card ≤ z := by
    rw [card_singleton,pow_one]
    linarith only [space.large]
  obtain ⟨u,m,_,ad⟩ := space.additional ext sample few wc a.sub large
    (show ((∅ : Names).card:ℝ) ≤ z^800 by simp; positivity)
  obtain ⟨e,eq,j⟩ := data _ m
  have actual (i) (l : i ∈ d.A) : ∃ x ∈ insert u ({v} : Names), d.G.Adj x i := by
    obtain ⟨x,h,t⟩ := full i l
    rw [mem_singleton.mp h] at t
    by_cases b : v ∈ exceptional d p.q (z^120) i
    · exact ⟨u,mem_insert_self _ _,a.actual u (wc m) i (j _ t)
        (avoids ad.safe l ⟨v,mem_singleton_self _,b⟩)⟩
    exact ⟨v,mem_insert_of_mem (mem_singleton_self _),a.actual v vc i t b⟩
  have con := (Joined.single (G:=d.G) v).add (mem_singleton_self _) e
  have b := test.full ext room ad.sample con actual (subset_insert u {v})
    (by simp [SimpleGraph.IsIndepSet])
  rw [sum_insert ad.out,sum_singleton,eq] at b
  linarith only [b]

end
end AHC.State.Sample
