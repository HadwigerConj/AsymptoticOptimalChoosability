import AsymptoticHadwiger.SelectWitnesses

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {X : Names}

/-- A finite family of profiles containing a copy of every profile in C. -/
def ProfilesAt (L : ℕ → ℕ → Prop) (C X : Names) :=
  ∀ x ∈ C, ∃ v ∈ X, ∀ j, L j x ↔ L j v

/-- The path and endpoint here are templates. The exceptional sets
must be avoided when choosing the actual free endpoints. -/
structure LabelTable (d : Data) (rate y : ℝ) (L : ℕ → ℕ → Prop)
    (C P N Z : Names) (b : ℕ) (pieces : Finset Names) (k : ℕ) : Prop where
  choose : ∀ D ⊆ pieces, D.card ≤ k → ∀ x ∈ C, ∀ i,
    Prescribed d rate y L N P b D i →
    ∃ j, Prescribed d rate y L N P b D j ∧ (L j x ↔ L i x) ∧
      exceptional d rate y j ⊆ Z

theorem select_table (vld : Extremal p F U d) (ny : 0 ≤ y) (nr : 0 ≤ p.ρ)
    (prof : ProfileRules p d y C L) (bc : b ∈ C) (classes : ProfilesAt L C X)
    (P N : Names) (pieces : Finset Names) (k : ℕ) :
    ∃ Z, LabelTable d p.q y L C P N Z b pieces k ∧
      (Z.card:ℝ) ≤ (((pieces.card:ℝ)+1)^k * (X.card*2)) * (y*(p.R*p.ρ)) := by
  let T := (shortLists pieces k) ×ˢ (X ×ˢ (univ : Finset Bool))
  let req (a : Finset Names × ℕ × Bool) (j : ℕ) :=
    Prescribed d p.q y L N P b a.1 j ∧ decide (L j a.2.1) = a.2.2
  have active (a) (_ : a ∈ T) (j) (h : req a j) : j ∈ d.A :=
    prof.active b bc j h.1.1.1
  obtain ⟨Z,c,ok⟩ := select_witnesses vld ny nr active
  refine ⟨Z,⟨?_⟩,c.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  · intro D sub len x m i e
    obtain ⟨v,l,eq⟩ := classes _ m
    have mem : (D,v,decide (L i v)) ∈ T :=
      mem_product.mpr ⟨in_shortLists.mpr ⟨sub,len⟩,mem_product.mpr ⟨l,mem_univ _⟩⟩
    obtain ⟨j,⟨h,r⟩,s⟩ := ok _ mem ⟨i,e,rfl⟩
    have same : L j v ↔ L i v := by simpa using r
    exact ⟨j,h,(eq j).trans (same.trans (eq i).symm),s⟩
  unfold T
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  exact_mod_cast Nat.mul_le_mul_right (X.card*2) (list_count pieces k)

theorem LabelTable.prepare (t : LabelTable d p.q y L C P N Z b pieces k)
    (fixed : v ∉ exceptions d p.q y N)
    (same : ∀ j, PrivateAt L P b j ↔ PrivateAt L S v j)
    (free : Disjoint (S \ N) Z) :
    PreparedEnd d p.q y L C S N v pieces k := by
  refine ⟨fixed,?_⟩
  rintro D sub len x m i ⟨h,e⟩
  obtain ⟨j,⟨pr,no,o⟩,eq,safe⟩ := t.choose D sub len x m i ⟨(same i).mpr h,e⟩
  refine ⟨j,⟨(same j).mp pr,no,o⟩,eq,?_⟩
  intro w a h
  by_cases r : w ∈ N
  · exact o w r h
  exact disjoint_left.mp free (mem_sdiff.mpr ⟨a,r⟩) (safe h)

end
end AHC.State.Sample
