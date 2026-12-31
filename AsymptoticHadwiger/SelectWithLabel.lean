import AsymptoticHadwiger.PreparedEnd

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {r : ℕ}

theorem EndSpace.select_with_label (s : EndSpace p d z δ L C P J k f n)
    (mn : MinimumOrder d p.q (z^120) L C P) (supply : MateSupply p d L C z)
    (a : LeftFamily p d (z^120) L P A f n) (ac : A ⊆ C)
    (many : ManyCopies L A (z^900))
    (w : PartialProfiles d z L C P W f n) (fml : PartialFamily d z L P W H f n)
    (rep : h ∈ J) (start : PrivateAt L P (f 0) h)
    (pre : PreparedEnd d p.q (z^120) L C P N (f n) pieces r)
    (miss : i ∈ misses d P) (pr : PrivateAt L P (f n) i)
    (sub : D ⊆ pieces) (small : D.card ≤ r)
    (no : ∀ W ∈ D, ¬AHC.Path.contact L W i)
    (seen : AHC.Path.contact L H i) :
    ∃ j B x u b, EndSelection p d z δ L C P B A W J k f n x j h u b ∧
      d.G.Adj (f n) j ∧ (∀ W ∈ D, ¬AHC.Path.contact L W j) ∧
      (chosenLabels L P A J (f n) u).Nonempty := by
  obtain ⟨v,vh,iv⟩ := seen
  have vw := fml.sub vh
  obtain ⟨t,top⟩ := w.maximal s ⟨v,vw⟩
  have it : L i t := (top.2 v vw (show i ∈ endProfile L P (f n) v from ⟨pr,iv⟩)).2
  have bp := s.setup.first.line.inside n le_rfl
  have select {x} (m : x ∈ C) := pre.from_miss s.setup.rules (s.setup.sub bp) bp miss pr sub small no m
  have pick : ∃ j, PrivateAt L P (f n) j ∧ d.G.Adj (f n) j ∧
      (∀ W ∈ D, ¬AHC.Path.contact L W j) ∧ (∀ x ∈ P, x ∉ exceptional d p.q (z^120) j) ∧
      L j t ∧ (¬completesEnd L P A (f n) t → AHC.Path.contact L H j) := by
    by_cases pair : completesEnd L P A (f n) t
    · obtain ⟨j,l,e,o,g,z⟩ := select (w.sub top.1)
      exact ⟨j,l,e,o,z,g.mpr it,fun h => (h pair).elim⟩
    obtain ⟨j,l,e,o,g,z⟩ := select (w.sub vw)
    have jt := (top.2 v vw (show j ∈ endProfile L P (f n) v from ⟨l,g.mpr iv⟩)).2
    exact ⟨j,l,e,o,z,jt,fun _ => ⟨v,vh,g.mpr iv⟩⟩
  obtain ⟨j,l,e,o,t,hit,alt⟩ := pick
  obtain ⟨B,x,u,b,r⟩ := s.select mn supply a ac many w top fml rep start l t hit alt
    (s.blocked l) subset_union_left subset_union_right
  exact ⟨j,B,x,u,b,r,e,o,s.setup.pat.chosen_nonempty s.setup.sub bp s.size
    (w.sub r.largest.1) ac (w.partialEnd u r.largest.1) a.chain⟩

end
end AHC.State.Sample
