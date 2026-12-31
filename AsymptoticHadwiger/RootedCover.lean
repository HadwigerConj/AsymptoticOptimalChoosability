import AsymptoticHadwiger.RootTransport
import AsymptoticHadwiger.RootDual
import AsymptoticHadwiger.CoverDuality
namespace AHC
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {R : Finset V → Prop} {B : ℝ}

open RootedBound
variable {G : SimpleGraph V} {A : Finset V} {w : V → ℝ} {t : ℕ}

/-- Reed and Seymour's fractional estimate with double demand on a root
clique. The bound does not require a restriction on the order. -/
theorem rooted_dual (minor : HadAtMost G t) (cl : G.IsClique ↑A)
    (test : ∀ I : Finset V, G.IsIndepSet ↑I → ∑ v ∈ I, w v ≤ 1) :
    objective A 2 w ≤ 2 * t := by
  classical
  cases isEmpty_or_nonempty V with
  | inl empty =>
    have eq : A = ∅ := Subsingleton.elim _ _
    simp [objective,eq]
  | inr nonempty =>
    let g : V → ℕ := fun v => (Fintype.equivFin V v).val
    have inj : Function.Injective g := Fin.val_injective.comp (Fintype.equivFin V).injective
    let f := Function.invFun g
    have left : Function.LeftInverse f g := Function.leftInverse_invFun inj
    let O := (univ \ A).image g
    let D := A.image g
    have right (x) (hx : x ∈ O ∪ D) : g (f x) = x := by
      rcases mem_union.mp hx with h|h <;> obtain ⟨v,_,rfl⟩ := mem_image.mp h <;> rw [left v]
    have back : Set.InjOn f ↑(O ∪ D) := by
      intro x hx y hy e
      exact (right x hx).symm.trans ((congrArg g e).trans (right y hy))
    have dis : Disjoint O D := by
      apply disjoint_left.mpr
      intro i ho hd
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ho
      obtain ⟨u,hu,e⟩ := mem_image.mp hd
      exact (mem_sdiff.mp hv).2 (inj e ▸ hu)
    have clique : (G.comap f).IsClique ↑D := by
      intro x hx y hy n
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      change G.Adj (f (g v)) (f (g u))
      rw [left v,left u]
      exact cl hv hu (inj.ne_iff.mp n)
    have bd (I : Finset ℕ) (s : I ⊆ O ∪ D) (ind : (G.comap f).IsIndepSet ↑I) :
        ∑ v ∈ I, (w ∘ f) v ≤ 1 := by
      have b := test _ (comap_independent f ind)
      rw [sum_image (back.mono (show (I : Set ℕ) ⊆ ↑(O ∪ D) from s))] at b
      exact b
    have result := numbered_dual dis clique (limited_comap minor back) bd
    have eq (S : Finset V) : ∑ v ∈ S.image g, (w ∘ f) v = ∑ v ∈ S, w v := by
      rw [sum_image inj.injOn]
      exact sum_congr rfl fun v _ => congrArg w (left v)
    unfold O D at result
    rw [eq,eq] at result
    exact result

theorem rooted_dual_general (minor : HadAtMost G t) (cl : G.IsClique ↑A)
    (test : ∀ I : Finset V, G.IsIndepSet ↑I → ∑ v ∈ I, w v ≤ 1)
    {L : ℝ} (hl : 2 ≤ L) : objective A L w ≤ L * t := by
  have b := rooted_dual minor cl test
  have r : ∑ i ∈ A, w i ≤ (t:ℝ) := by
    have bound (i) (_ : i ∈ A) : w i ≤ 1 := by
      simpa using test {i} (by simp [SimpleGraph.IsIndepSet])
    have sz := minor.clique_card cl
    exact (sum_le_sum bound).trans (by simpa using (Nat.cast_le.mpr sz : (A.card:ℝ) ≤ t))
  unfold objective at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hl)]

/-- Theorem 3 for an empty multiset of exclusions, with no error term. -/
theorem rooted_cover (minor : HadAtMost G t) (cl : G.IsClique ↑A)
    (ht : 0 < t) {L : ℝ} (hl : 2 ≤ L) :
    ∃ μ, Cover G A 0 L μ ∧ (∑ I, μ I) = (t:ℝ) ∧
      ∀ v, marginal μ v = demand A L v := by
  apply cover_of_dual (by simp) (by linarith) (by positivity)
  intro w hw
  exact rooted_dual_general minor cl (fun I h => hw.bound I ⟨h,by simp⟩) hl

end
end AHC
