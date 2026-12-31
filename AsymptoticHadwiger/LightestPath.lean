import AsymptoticHadwiger.ChooseMinimumPath
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}

/-- Among minimum-order sampled connected sets in the smaller domain
that meet all labels, minimise total rounded weight. -/
def Lightest (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop) (C P : Names) :=
  ∀ T ⊆ C, T.card = P.card → Sampled d p.q y T → Joined d.G T → Path.Meets L ↑d.A T →
    (∑ v ∈ P, rounded p d v) ≤ ∑ v ∈ T, rounded p d v

theorem Domains.lightest (dom : Domains p d z δ L C D B κ)
    (space : SamplingSpace p U z) (ext : Extremal p F U d) (test : TestBounds p (z^120) z)
    (room : Room p) (rate : p.L - 1 = 1 + δ) (hd : 0 < δ) (hs : δ ≤ 1/100)
    (pc : P ⊆ C) (a : FirstPath d p.q (z^120) L P f n (rounded p d) (1+δ))
    (mn : MinimumOrder d p.q (z^120) L D P) :
    ∃ T g m, T ⊆ C ∧ FirstPath d p.q (z^120) L T g m (rounded p d) (1+δ) ∧
      MinimumOrder d p.q (z^120) L D T ∧ Lightest p d (z^120) L C T := by
  let V := C.powerset.filter fun T => T.card = P.card ∧ Sampled d p.q (z^120) T ∧
    Joined d.G T ∧ Path.Meets L ↑d.A T
  have h : P ∈ V := mem_filter.mpr ⟨mem_powerset.mpr pc,rfl,a.sample,a.eq ▸ a.line.joined,a.full⟩
  obtain ⟨T,v,lo⟩ := exists_min_image V (fun T => ∑ x ∈ T, rounded p d x) ⟨P,h⟩
  obtain ⟨b,e,s,j,m⟩ := mem_filter.mp v
  have tc := mem_powerset.mp b
  have mt : MinimumOrder d p.q (z^120) L D T := by unfold MinimumOrder; rw [e]; exact mn
  have size := e.le.trans ((Nat.le_add_right _ _).trans (a.capacity hd hs))
  obtain ⟨g,r,line⟩ := dom.first space ext test room rate hd tc s j m size mt
  exact ⟨T,g,r,tc,line,mt,fun W c k sa co fu =>
    lo W (mem_filter.mpr ⟨mem_powerset.mpr c,k.trans e,sa,co,fu⟩)⟩

end
end AHC.State.Sample
