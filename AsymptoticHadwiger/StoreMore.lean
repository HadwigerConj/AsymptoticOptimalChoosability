import AsymptoticHadwiger.StoredBound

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

theorem new_active (F : Finset V) (T : V → Finset V) (outside : Disjoint X L)
    (inc : U ⊆ L) :
    active (insert a F) (Function.update T a X) U = insert a (active F T U) := by
  ext x
  by_cases e : x = a
  · subst x
    simp [active,outside.mono_right inc]
  simp [active,e]

theorem store_more (pack : Pack G L F T ((t:ℝ)^γ)) (cov : S ⊆ F.biUnion T)
    (sub : ∀ a ∈ active F T U, N a ⊆ front G (T a) U)
    (p : Diagram U (active F T U) N k t γ σ) (stable : p.Stable)
    (inc : U ⊆ L) (out : Disjoint X L) (con : (G.induce (X:Set V)).Connected)
    (size : (X.card:ℝ) ≤ (t:ℝ)^γ) (sz : (front G X U).card ≤ 2*t)
    (fail : ¬ p.Serves (front G X U)) :
    Stored G k t γ σ (L ∪ X) U (S ∪ X) := by
  obtain ⟨⟨a,m⟩⟩ := con.nonempty
  have free := pack.fresh out m
  let T' := Function.update T a X
  let N' := Function.update N a (front G X U)
  have old (x) (e : x ∈ F) : T' x = T x :=
    Function.update_of_ne (fun z : x = a => free (z ▸ e)) _ _
  refine ⟨insert a F,T',N',pack.add out m con size,?_,?_,?_⟩
  · intro y u
    rcases mem_union.mp u with v|v
    · obtain ⟨x,f,yx⟩ := mem_biUnion.mp (cov v)
      exact mem_biUnion.mpr ⟨x,mem_insert_of_mem f,by rw [old x f]; exact yx⟩
    exact mem_biUnion.mpr ⟨a,mem_insert_self _ _,by simp [T',v]⟩
  · unfold T'
    rw [new_active F T (a:=a) out inc]
    intro x e
    rcases mem_insert.mp e with z|u
    · subst x
      simp [N']
    have ne : x ≠ a := fun z => free (z ▸ (mem_filter.mp u).1)
    simpa only [N',Function.update_of_ne ne] using sub x u
  unfold T'
  rw [new_active F T (a:=a) out inc]
  exact p.extend stable (fun z => free (mem_filter.mp z).1) (filter_subset _ _) sz fail
end
end AHC.Levels
