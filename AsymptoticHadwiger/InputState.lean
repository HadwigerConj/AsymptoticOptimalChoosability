import AsymptoticHadwiger.Encoding
import AsymptoticHadwiger.InitialState
import AsymptoticHadwiger.GrowthParameters
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

open Real
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A : Finset V} {E : Multiset (Finset V)} {w : V → ℝ} {t : ℕ} {δ α : ℝ}
namespace Numbering
variable (b : Numbering V)

def images (b : Numbering V) (E : Multiset (Finset V)) : Images :=
  E.map fun J => J.image b.g

omit [DecidableEq V] in
theorem images_cost (ht : 1 < (t : ℝ)) (sizes : ∀ I ∈ E, 2 ≤ I.card) :
    cost ((t : ℝ)^(-0.03:ℝ)) (b.images E) = AHC.cost t E := by
  induction E using Multiset.induction_on with
  | empty => simp [images,cost,AHC.cost]
  | cons I E ih =>
    have h := ih (fun _ z => sizes _ (Multiset.mem_cons_of_mem z))
    have s := sizes I (by simp)
    simp only [cost,AHC.cost,images,Multiset.map_cons,Multiset.sum_cons,price,
      card_image_of_injective _ b.left.injective] at h ⊢
    rw [h,← rpow_mul_natCast (by positivity : (0:ℝ) ≤ t),Nat.cast_sub (by omega),Nat.cast_one]

def initial (G : SimpleGraph V) (A : Finset V) (E : Multiset (Finset V)) (w : V → ℝ) :=
  start (b.graph G) b.names (A.image b.g) (b.images E) (w ∘ b.f)

theorem input_valid (hd : 0 < δ) (ht : 1 < (t : ℝ)) (i : Input t α G A E)
    (dual : Dual G E w) :
    Valid (paperParams δ hd t ht) (b.graph G) b.names (b.initial G A E w) := by
  have tp : 1 ≤ t := by exact_mod_cast ht.le
  apply start_valid (encode_minor tp i.minor b.inj) (image_subset_image (subset_univ _))
  · intro x hx y hy n
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact (b.adj G v u).mpr (i.clique hv hu (fun e => n (congrArg b.g e)))
  · intro I hi
    obtain ⟨J,hj,rfl⟩ := Multiset.mem_map.mp hi
    rw [card_image_of_injective _ b.left.injective]
    exact ⟨image_subset_image (subset_univ _),(i.sizes J hj).1,Nat.le_floor (i.sizes J hj).2⟩
  · exact fun x _ => dual.nonneg (b.f x)
  · intro Q sub legal
    have ok : Legal G E (Q.image b.f) := by
      constructor
      · intro x hx y hy n e
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
        exact legal.1 hv hu (fun eq => n (congrArg b.f eq)) ⟨sub hv,sub hu,e⟩
      · intro J hj bad
        apply legal.2 (J.image b.g) (Multiset.mem_map.mpr ⟨J,hj,rfl⟩)
        intro x hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp (bad hu)
        rwa [b.right v (sub hv)]
    have z := dual.bound _ ok
    rw [sum_image (b.inj.mono (show (Q : Set ℕ) ⊆ ↑b.names from sub))] at z
    exact z

theorem input_score (hd : 0 < δ) (ht : 1 < (t : ℝ)) (i : Input t α G A E)
    (w : V → ℝ) :
    let p := paperParams δ hd t ht
    score p b.names (b.initial G A E w) =
      objective A (2+δ) w / (2+δ) + p.β * (A.card - AHC.cost t E) - p.τ * A.card := by
  intro p
  have sub : A.image b.g ⊆ b.names := image_subset_image (subset_univ A)
  unfold initial
  rw [start_score _ _ _ _ _ _ sub, b.sum, card_image_of_injective _ b.left.injective]
  have e : b.names \ A.image b.g = (univ \ A).image b.g := by
    unfold names
    exact (image_sdiff univ A b.left.injective).symm
  have ec : cost p.q (b.images E) = AHC.cost t E :=
    b.images_cost ht (fun _ h => (i.sizes _ h).1)
  rw [e,b.sum,ec,objective,add_div,mul_div_cancel_left₀ _ (by linarith : 2+δ ≠ 0),show p.L = 2+δ from rfl]
  ring

end Numbering

end
end AHC.State
