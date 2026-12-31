import AsymptoticHadwiger.ExcludeComparable
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

/-- The data preserved by a copy of an ordered configuration.
Actual contacts with labels need not be preserved. -/
structure Replica (p : Params) (d : Data) (L : ℕ → ℕ → Prop) (S : Names) (σ : ℕ → ℕ) : Prop where
  inj : Set.InjOn σ (↑S : Set ℕ)
  adj : ∀ x ∈ S, ∀ v ∈ S, d.G.Adj (σ x) (σ v) ↔ d.G.Adj x v
  weight : ∀ x ∈ S, rounded p d (σ x) = rounded p d x
  label : ∀ x ∈ S, ∀ i, L i (σ x) ↔ L i x

open PathPair
namespace Replica
variable {σ : ℕ → ℕ} (r : Replica p d L S σ)
include r

theorem onSet (b : P ⊆ S) : Set.InjOn σ (↑P : Set ℕ) :=
  r.inj.mono (show (↑P : Set ℕ) ⊆ ↑S from b)

theorem card (b : P ⊆ S) : (P.image σ).card = P.card :=
  card_image_of_injOn (r.onSet b)

theorem erase (b : P ⊆ S) (v : x ∈ S) :
    (P.image σ).erase (σ x) = (P.erase x).image σ := by
  ext t
  constructor
  · intro h
    obtain ⟨n,m⟩ := mem_erase.mp h
    obtain ⟨u,a,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e => n (congrArg σ e),a⟩)
  intro h
  obtain ⟨u,a,rfl⟩ := mem_image.mp h
  obtain ⟨e,l⟩ := mem_erase.mp a
  exact mem_erase.mpr ⟨fun j => e (r.inj (b l) v j),mem_image_of_mem _ l⟩

theorem priv (b : P ⊆ S) (v : x ∈ S) :
    PrivateAt L (P.image σ) (σ x) i ↔ PrivateAt L P x i := by
  constructor
  · intro h
    exact ⟨(r.label _ v _).mp h.1,fun u m l =>
      r.inj (b m) v (h.2 _ (mem_image_of_mem _ m) ((r.label _ (b m) _).mpr l))⟩
  intro h
  refine ⟨(r.label _ v _).mpr h.1,?_⟩
  intro t m l
  obtain ⟨u,a,rfl⟩ := mem_image.mp m
  exact congrArg σ (h.2 _ a ((r.label _ (b a) _).mp l))

theorem marked (b : P ⊆ S) (v : x ∈ P) (h : Marked L P x) : Marked L (P.image σ) (σ x) := by
  obtain ⟨i,m⟩ := h
  exact ⟨i,(r.priv b (b v)).mpr m⟩

theorem away (b : W ⊆ S) (h : ∀ t ∈ W, ¬L i t) : ∀ t ∈ W.image σ, ¬L i t := by
  intro t m l
  obtain ⟨v,w,rfl⟩ := mem_image.mp m
  exact h _ w ((r.label _ (b w) _).mp l)

theorem line (b : P ⊆ S) (a : Line d.G P f n) : Line d.G (P.image σ) (σ ∘ f) n :=
  ⟨fun i h => mem_image_of_mem _ (a.inside i h),
    fun i h j k eq => a.inj i h j k (r.inj (b (a.inside i h)) (b (a.inside j k)) eq),
    fun i h j k => (r.adj _ (b (a.inside i h)) _ (b (a.inside j k))).trans (a.adj i h j k)⟩

end Replica
end
end AHC.State.Sample
