import AsymptoticHadwiger.SampleLargest

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

variable {R : Names}

def completesEnd (L : ℕ → ℕ → Prop) (P A : Names) (b u : ℕ) :=
  ∃ v ∈ A, pairCovers L P b u v

theorem completes_iff (m : ∀ j, L j x ↔ L j u) :
    completesEnd L P A b x ↔ completesEnd L P A b u := by
  simp only [completesEnd,pairCovers,m]

structure PartialFamily (d : Data) (z : ℝ) (L : ℕ → ℕ → Prop)
    (P W H : Names) (f : ℕ → ℕ) (n : ℕ) : Prop where
  sub : H ⊆ W
  many : ManyCopies L H (z^900)
  attach : ∀ x ∈ H, ∀ t ∈ P.erase (f n), d.G.Adj t x ↔ t = f (n-1)

theorem EndSpace.add_partial (s : EndSpace p d z δ L C P J k f n)
    (mn : MinimumOrder d p.q (z^120) L C P)
    (a : LeftFamily p d (z^120) L P A f n) (ac : A ⊆ C)
    (w : PartialProfiles d z L C P W f n) (uw : u ∈ W)
    (fml : PartialFamily d z L P W H f n)
    (loss : (Z.card:ℝ) ≤ z^800)
    (e : ExtensionBy p d z C Z P R 2) (member : u ∈ R) (up : u ∉ P)
    (high : A.Nonempty → b ∈ A ∩ R ∧ ∀ v ∈ A, profileLe L v b)
    (ui : L i u)
    (alt : ¬completesEnd L P A (f n) u → AHC.Path.contact L H i) :
    ∃ x B, ExtensionBy p d z C Z P B 3 ∧ R ⊆ B ∧ x ∈ B ∧ x ∈ W ∧
      x ∉ P ∧ x ∉ Z ∧ L i x ∧ (∀ v ∈ A, pairCovers L P (f n) u v → x = u) ∧
      ∀ t ∈ P.erase (f n), d.G.Adj t x ↔ t = f (n-1) := by
  by_cases pair : completesEnd L P A (f n) u
  · obtain ⟨v,va,cover⟩ := pair
    obtain ⟨m,top⟩ := high ⟨_,va⟩
    obtain ⟨ba,br⟩ := mem_inter.mp m
    have ub := (mem_union.mp (e.extra member)).resolve_left up
    refine ⟨u,R,⟨e.sub,e.extra,e.sample,e.card.trans (by omega)⟩,Subset.rfl,
      member,uw,up,(mem_sdiff.mp ub).2,ui,fun _ _ _ => rfl,?_⟩
    apply s.attach_top mn a ac ba w uw
      (e.sample.mono (insert_subset member (insert_subset br e.sub)))
    exact fun j h => (cover _ h).imp_right (top v va j)
  obtain ⟨t,m,l⟩ := alt pair
  obtain ⟨F,U,space,vld⟩ := s.space
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (e.card.trans (show P.card+2 ≤ P.card+3 by omega))).trans s.few
  obtain ⟨x,h,eq,no,r⟩ := fml.many.pick m space vld e.sample few loss
    (fml.sub.trans w.sub) s.setup.rules.sub
  exact ⟨x,_,e.add r no,subset_insert _ _,mem_insert_self _ _,fml.sub h,
    fun b => r.out (e.sub b),no,(eq _).mp l,fun v a b => (pair ⟨v,a,b⟩).elim,
    fml.attach x h⟩

end
end AHC.State.Sample
