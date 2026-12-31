import AsymptoticHadwiger.TranslatedExclusions
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical
variable {q s u b : ℝ} {E : Images} {I J P A T W : Names} {a x m : ℕ}

variable {G : SimpleGraph ℕ} {U H X R : Names} {φ : ℕ → ℕ} {f level : ℝ} {w stamp : ℕ → ℝ}
  {E₀ : Images}

variable {F : Finset (Nodes A W)} {roots block : ↥A → Names} {c : ↥A → ℕ}


def ordinaryNames (F : Finset (Nodes A W)) := (F \ groupRoots ↥A W).image nameOf

def score (W : Names) (block : ↥A → Names) (w : ℕ → ℝ) : Nodes A W → ℝ :=
  Sum.elim (fun a => ∑ v ∈ block a, w v) (fun v => w v.val)

theorem mem_ordinaryNames : x ∈ ordinaryNames F ↔ ∃ v : ↥W, Sum.inr v ∈ F ∧ v.val = x := by
  constructor
  · intro h
    obtain ⟨v,e,rfl⟩ := mem_image.mp h
    obtain ⟨k,n⟩ := mem_sdiff.mp e
    cases v with
    | inl a => exact (n (in_groupRoots.mpr ⟨a,rfl⟩)).elim
    | inr v => exact ⟨v,k,rfl⟩
  rintro ⟨v,k,rfl⟩
  exact mem_image.mpr ⟨.inr v,mem_sdiff.mpr ⟨k,by simp⟩,rfl⟩

theorem ordinary_subset (F : Finset (Nodes A W)) : ordinaryNames F ⊆ W := by
  intro x e
  obtain ⟨v,_,rfl⟩ := mem_ordinaryNames.mp e
  exact v.property

theorem ordinary_score (sep : Disjoint A W) (F : Finset (Nodes A W))
    (block : ↥A → Names) (w : ℕ → ℝ) :
    ∑ u ∈ F \ groupRoots ↥A W, score W block w u = ∑ x ∈ ordinaryNames F, w x := by
  rw [ordinaryNames,sum_image (names_injective sep).injOn]
  refine sum_congr rfl ?_
  rintro (a|v) e
  · exact ((mem_sdiff.mp e).2 (in_groupRoots.mpr ⟨a,rfl⟩)).elim
  rfl

theorem all_ordinary (A W : Names) :
    ordinaryNames (univ : Finset (Nodes A W)) = W := by
  ext v
  simp [mem_ordinaryNames]

theorem group_score (W : Names) (block : ↥A → Names) (w : ℕ → ℝ) :
    ∑ u ∈ groupRoots ↥A W, score W block w u = ∑ a : ↥A, ∑ x ∈ block a, w x := by
  symm
  refine sum_bij (fun a _ => Sum.inl a) (fun a _ => in_groupRoots.mpr ⟨a,rfl⟩)
    (fun _ _ _ _ h => Sum.inl.inj h) ?_ (fun _ _ => rfl)
  intro v h
  obtain ⟨a,rfl⟩ := in_groupRoots.mp h
  exact ⟨a,mem_univ _,rfl⟩

theorem ordinary_indep (ind : (contract G W roots block c).IsIndepSet ↑F) :
    G.IsIndepSet ↑(ordinaryNames F) := by
  intro x hx y hy ne e
  obtain ⟨v,l,rfl⟩ := mem_ordinaryNames.mp hx
  obtain ⟨u,k,rfl⟩ := mem_ordinaryNames.mp hy
  have n : (Sum.inr v : Nodes A W) ≠ Sum.inr u :=
    fun z => ne (congrArg Subtype.val (Sum.inr.inj z))
  exact ind l k n ⟨n,v.val,mem_singleton_self _,u.val,mem_singleton_self _,e⟩

theorem group_indep (ind : (contract G W roots block c).IsIndepSet ↑F)
    (a : ↥A) (h : Sum.inl a ∈ F) (indB : G.IsIndepSet ↑(block a)) :
    G.IsIndepSet ↑(block a ∪ ordinaryNames F) := by
  have cross (x) (hx : x ∈ block a) (y) (hy : y ∈ ordinaryNames F) (e : G.Adj x y) : False := by
    obtain ⟨v,l,rfl⟩ := mem_ordinaryNames.mp hy
    exact ind h l (by simp) ⟨by simp,x,by simp [groupSet,hx],
      v.val,mem_singleton_self _,e⟩
  intro x hx y hy ne e
  rcases mem_union.mp hx with b|i <;> rcases mem_union.mp hy with d|j
  · exact indB b d ne e
  · exact cross _ b _ j e
  · exact cross _ d _ i e.symm
  exact ordinary_indep ind i j ne e
end
end AHC.Earlier
