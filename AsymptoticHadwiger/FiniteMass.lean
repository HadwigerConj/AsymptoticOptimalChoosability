import AsymptoticHadwiger.Separation
import AsymptoticHadwiger.DualBox

namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {S : Names}

def forget (S : Names) (I : Finset S) : Names := I.map (Function.Embedding.subtype _)

def liftSet (S Q : Names) : Finset S := Q.subtype (· ∈ S)

theorem forget_lift {Q : Names} (s : Q ⊆ S) : forget S (liftSet S Q) = Q :=
  subtype_map_of_mem (fun _ h => s h)

theorem mem_forget (I : Finset S) (x : S) : x.val ∈ forget S I ↔ x ∈ I := by
  simp [forget]

theorem lift_forget (I : Finset S) : liftSet S (forget S I) = I := by
  ext x
  exact mem_subtype.trans (mem_forget I x)

theorem sum_forget (S : Names) (f : Names → ℝ) :
    ∑ Q ∈ S.powerset, f Q = ∑ I : Finset S, f (forget S I) := by
  symm
  refine sum_bij (fun I _ => forget S I) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro I _
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  · intro I _ J _ e
    exact (lift_forget I).symm.trans ((congrArg (liftSet S) e).trans (lift_forget J))
  · intro Q hQ
    exact ⟨liftSet S Q,mem_univ _,forget_lift (mem_powerset.mp hQ)⟩

theorem finite_mass {B : ℝ} {a : ℕ → ℝ} {R : Names → Prop}
    (pos : 0 < B) (nn : ∀ x ∈ S, 0 ≤ a x) (empty : R ∅)
    (down : ∀ I, R I → ∀ J ⊆ I, R J)
    (test : ∀ w : ℕ → ℝ, (∀ x ∈ S, 0 ≤ w x) →
      (∀ I, I ⊆ S → R I → ∑ x ∈ I, w x ≤ 1) → ∑ x ∈ S, a x * w x ≤ B) :
    ∃ μ : Names → ℝ, (∀ Q ∈ S.powerset, 0 ≤ μ Q) ∧
    (∀ Q ∈ S.powerset, μ Q ≠ 0 → R Q) ∧ (∑ Q ∈ S.powerset, μ Q) = B ∧
    ∀ x ∈ S, (∑ Q ∈ S.powerset, if x ∈ Q then μ Q else 0) = a x := by
  have h : (fun x : S => a x) ∈ attainable (fun I => R (forget S I)) B := by
    refine exact_mass pos (fun x => nn _ x.property) (by simpa [forget] using empty)
      (fun _ hi _ s => down _ hi _ (map_subset_map.mpr s)) ?_
    intro w hw bound
    let g (x : ℕ) := if h : x ∈ S then w ⟨x,h⟩ else 0
    have eq (I : Finset S) : (∑ x ∈ forget S I, g x) = ∑ x ∈ I, w x := by
      unfold forget
      rw [sum_map]
      exact sum_congr rfl fun x _ => dif_pos x.property
    have b := test g (by intro x hx; simpa [g,hx] using hw ⟨x,hx⟩) (by
      intro I s r
      rw [← forget_lift s,eq]
      exact bound _ (by rwa [forget_lift s]))
    rw [← sum_attach] at b
    simpa [g] using b
  obtain ⟨m,n,r,t,e⟩ := h
  refine ⟨fun Q => m (liftSet S Q),fun _ _ => n _,?_,?_,?_⟩
  · intro Q hQ nz
    simpa only [forget_lift (mem_powerset.mp hQ)] using r _ nz
  · rw [sum_forget]
    simpa only [lift_forget] using t
  · intro x hx
    rw [sum_forget]
    have u := e ⟨x,hx⟩
    simp only [marginal] at u
    simpa only [lift_forget,mem_forget (S := S) _ ⟨x,hx⟩] using u

end
end AHC.State
