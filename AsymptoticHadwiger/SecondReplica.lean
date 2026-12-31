import AsymptoticHadwiger.TransportCopy
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}


/-- Every retained configuration has a copy in the preceding domain
avoiding a prescribed set. P is the distinguished subset of the sample. -/
def Repeated (p : Params) (d : Data) (z : ℝ) (C D : Names) (κ : ℕ → Names) (k : ℕ) :=
  ∀ S ⊆ C, S.Nonempty → S.card ≤ k → Sampled d p.q (z^120) S →
  ∀ P ⊆ S, (∀ v ∈ S \ P, v ∉ exceptions d p.q (z^120) P) →
  ∀ E : Names, (E.card:ℝ) ≤ z^600 →
  ∃ σ : ℕ → ℕ, Set.InjOn σ (↑S : Set ℕ) ∧
    (∀ x ∈ S, ∀ v ∈ S, d.G.Adj (σ x) (σ v) ↔ d.G.Adj x v) ∧
    (∀ v ∈ S, κ (σ v) = κ v) ∧ S.image σ ⊆ D ∧
    Sampled d p.q (z^120) (S.image σ) ∧
    (∀ v ∈ S.image σ \ P.image σ, v ∉ exceptions d p.q (z^120) (P.image σ)) ∧
    Disjoint (S.image σ) E
namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)
variable {D : Names} {σ : ℕ → ℕ}

theorem second_copy {κ : ℕ → Names} (wide : c.Wider D) (sub : C ⊆ D)
    (ix : Classes.Index p d z L D κ) (th : Thick d D κ z)
    (many : Repeated p d z C D κ ⌈6/δ⌉₊)
    (few : (2:ℝ)^⌈6/δ⌉₊ ≤ z)
    (ctrl : ∀ b : ReturnCopy p d z δ L D J G cost, b.Control U) :
    ∃ b b' : ReturnCopy p d z δ L D J G cost, b.Comparable b' := by
  obtain ⟨b,bs,bp,ba⟩ := c.larger_domain wide sub few
  obtain ⟨_,_,space,_⟩ := c.space.space
  have size := (b.start_excluded few).trans
    (pow_le_pow_right₀ (by linarith only [space.large] : 1 ≤ z) (by decide : 401 ≤ 600))
  obtain ⟨σ,inj,adj,eq,into,sample,avoid,dis⟩ := many c.S c.config.inside ⟨_,c.at_start⟩
    ((Nat.le_add_right _ _).trans c.width) c.config.sampled c.P c.pair.ps
    (by rw [c.rest]; exact c.config.safe) _ size
  have data (v) (m : v ∈ c.S) := ix.same _ (into (mem_image_of_mem σ m)) _
    (sub (c.config.inside m)) (eq v m)
  have r : Replica p d L c.S σ :=
    ⟨inj,adj,fun _ m => (data _ m).1,fun _ m => (data _ m).2⟩
  obtain ⟨b',ss,pp,aa⟩ := c.transport wide r into sample avoid few
  refine ⟨b,b',⟨?_,?_⟩,?_,?_,?_⟩
  · rw [bs,ba,ss,aa]
    exact fun _ => (r.priv Subset.rfl c.at_start).mpr
  · rw [ss]
    exact fun v m e => disjoint_left.mp dis m (mem_union_left _ (mem_union_right _ e))
  · rw [bp,ba,pp,aa]
    exact fun _ => (r.priv c.pair.ps c.at_start).symm
  · rw [aa,ba]
    exact r.weight _ c.at_start
  apply b.group_sub (ctrl b) ix th few
  rw [aa]
  have m := mem_image_of_mem σ c.at_start
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨into m,by rw [ba]; exact eq _ c.at_start⟩,
    disjoint_left.mp dis m⟩

end ReturnCopy
end
end AHC.State.Sample
