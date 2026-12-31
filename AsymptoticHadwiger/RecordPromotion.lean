import AsymptoticHadwiger.StoreMore
import AsymptoticHadwiger.RetainedMinor
import AsymptoticHadwiger.PromotionSystem

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}
variable {A F W D Y L : Finset V} {P : V → Finset V} {x y z : V} {a : V}
variable {d : ℝ} {T : V → Finset V} {Q : V → Set V}

def Protected (G : SimpleGraph V) (k t : ℕ) (γ ξ : ℝ) (L U : Finset V) :=
  ∃ J : SimpleGraph V, Nonempty (Retained G J L U) ∧ ∀ X : Finset V,
    Disjoint X L → (G.induce (X:Set V)).Connected → (X.card:ℝ) ≤ (t:ℝ)^γ →
    (front G X U).card ≤ 2*t → Dense J (front G X U) t γ ∧
    Earlier.Common J (front G X U) ∅ k ξ t

theorem Stored.step (h : Stored G k t γ (ξ^3) L U S) (inc : U ⊆ L) (pos : 0 ≤ ξ)
    (fail : ¬ Protected G k t γ ξ L U) :
    ∃ X, X.Nonempty ∧ Disjoint X L ∧ Stored G k t γ (ξ^3) (L ∪ X) U (S ∪ X) := by
  obtain ⟨F,T,N,pack,cov,sub,⟨u⟩⟩ := h
  obtain ⟨p,stable⟩ := u.stabilise
  have off : Disjoint (active F T U) U :=
    disjoint_left.mpr fun _ m => pack.outside m
  have contact (a) (m : a ∈ active F T U) (v) (e : v ∈ N a) :=
    pack.connects m (sub a m e)
  have mark (x) (m : x ∈ active F T U ∪ U) : x ∈ branches T U x := by
    rcases mem_union.mp m with e|e
    · simp [branches,pack.outside e,pack.mark _ (mem_filter.mp e).1]
    simp [branches,e]
  have inside (x) (m : x ∈ active F T U ∪ U) : branches T U x ⊆ ↑L := by
    rcases mem_union.mp m with e|e
    · rw [branches,if_neg (pack.outside e)]
      exact coe_subset.mpr (pack.sub _ (mem_filter.mp e).1)
    rw [branches,if_pos e]
    exact Set.singleton_subset_iff.mpr (inc e)
  by_contra none
  apply fail
  refine ⟨_,⟨p.retained (pack.family U) off contact mark inside⟩,?_⟩
  intro X out con size sz
  apply p.satisfies (pack.family U) off contact (filter_subset _ _) pos _ rfl
  by_contra bad
  obtain ⟨⟨x,m⟩⟩ := con.nonempty
  exact none ⟨X,⟨x,m⟩,out,store_more pack cov sub p stable inc out con size sz bad⟩

end
noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {k t : ℕ} {γ ξ : ℝ}

def recordSystem [Fintype V] (minor : HadAtMost G t) (pos : 0 ≤ ξ)
    (bd : RecordBound k t γ (ξ^3)) : System V where
  rate := recordRate γ t
  nonneg := by unfold recordRate; positivity
  valid := Stored G k t γ (ξ^3)
  done := Protected G k t γ ξ
  empty := Stored.empty _ _ _ _ _
  mono l u h := h.mono l u
  bound h := bd minor h
  step inc h fail := h.step inc pos fail
end
end AHC.Levels
