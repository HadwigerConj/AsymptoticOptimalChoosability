import AsymptoticHadwiger.SearchSteps
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

variable {G : SimpleGraph ℕ} {U H X R : Names} {φ : ℕ → ℕ} {f level : ℝ} {w stamp : ℕ → ℝ}
  {E₀ : Images}

/-- A test on original vertices. The map φ sends each selected
vertex to its group label, fixing vertices still available. -/
structure Survives (G : SimpleGraph ℕ) (U A : Names) (φ : ℕ → ℕ) (E : Images)
    (T : Names) : Prop where
  sub : T ⊆ U
  independent : G.IsIndepSet ↑T
  one : (T.image φ ∩ A).card ≤ 1
  avoids : ∀ J ∈ E, ¬J ⊆ T.image φ

/-- The score of an original test set is bounded by the level when
its group was created, or the current level if no group occurs. -/
structure Record (G : SimpleGraph ℕ) (E₀ : Images) (w : ℕ → ℝ) (m : ℕ)
    (U A : Names) (φ : ℕ → ℕ) (E : Images) (f : ℝ) (stamp : ℕ → ℝ) : Prop where
  unassigned : ∀ v ∈ U, φ v ∉ A → φ v = v
  bound : ∀ T, Survives G U A φ E T → Legal G E₀ T ∧ T.card ≤ m ∧
    (Disjoint (T.image φ) A → ∑ v ∈ T, w v ≤ f) ∧
    ∀ a ∈ T.image φ ∩ A, ∑ v ∈ T, w v ≤ stamp a

theorem Survives.expand (h : Survives G U (insert a A) (identify P a ∘ φ)
    (update P a (insert a A) E) T)
    (fixed : ∀ j ∈ A, identify P a j = j) :
    Survives G U A φ E T ∧ (T.image φ ∩ A) ⊆ T.image (identify P a ∘ φ) ∩ insert a A := by
  have sub : (T.image φ ∩ A) ⊆ T.image (identify P a ∘ φ) ∩ insert a A := by
    intro j m
    obtain ⟨b,k⟩ := mem_inter.mp m
    obtain ⟨x,u,e⟩ := mem_image.mp b
    exact mem_inter.mpr ⟨mem_image.mpr ⟨x,u,by rw [Function.comp_apply,e,fixed j k]⟩,mem_insert_of_mem k⟩
  exact ⟨⟨h.sub,h.independent,(card_le_card sub).trans h.one,
    expand_update h.one h.avoids (by rw [image_image])⟩,sub⟩

namespace Record
variable (cert : Record G E₀ w m U A φ E f stamp)
include cert

theorem merge (fixed : ∀ j ∈ A, identify P a j = j)
    {stamp' : ℕ → ℝ} (old : ∀ j ∈ A, stamp' j = stamp j)
    (new : f ≤ stamp' a) :
    Record G E₀ w m U (insert a A) (identify P a ∘ φ) (update P a (insert a A) E) f stamp' := by
  have outside (v) (u : v ∈ U) (off : (identify P a ∘ φ) v ∉ insert a A) :
      (identify P a ∘ φ) v = v ∧ φ v ∉ A := by
    have k : φ v ∉ P := fun p => off (by simp [identify,p])
    have e : (identify P a ∘ φ) v = φ v := fixed_outside k _
    have n : φ v ∉ A := fun b => off (e.symm ▸ mem_insert_of_mem b)
    exact ⟨e.trans (cert.unassigned _ u n),n⟩
  refine ⟨fun v u b => (outside v u b).1,?_⟩
  intro T h
  obtain ⟨surv,sub⟩ := h.expand fixed
  obtain ⟨legal,size,plain,group⟩ := cert.bound T surv
  refine ⟨legal,size,fun d => plain (disjoint_left.mpr (fun x m h =>
    (disjoint_left.mp d (mem_inter.mp (sub (mem_inter.mpr ⟨m,h⟩))).1) (mem_insert_of_mem h))),?_⟩
  intro j m
  rcases (T.image φ ∩ A).eq_empty_or_nonempty with e|⟨b,k⟩
  · have ja : j = a := by
      obtain ⟨r,l⟩ := mem_inter.mp m
      obtain ⟨x,u,rfl⟩ := mem_image.mp r
      by_cases n : φ x ∈ P
      · simp [identify,n]
      have z : (identify P a ∘ φ) x = φ x := fixed_outside n _
      rw [z] at l ⊢
      exact (mem_insert.mp l).resolve_right fun b =>
        (notMem_empty (φ x)) (e ▸ mem_inter.mpr ⟨mem_image_of_mem φ u,b⟩)
    subst j
    exact (plain (disjoint_iff_inter_eq_empty.mpr e)).trans new
  have eq := card_le_one.mp h.one j m b (sub k)
  rw [eq,old b (mem_inter.mp k).2]
  exact group b k
end Record
end
end AHC.Earlier
