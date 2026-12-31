import AsymptoticHadwiger.TokenWeights
namespace AHC.Tokens
open Finset Containers Earlier
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X Y I : Finset V}
  {U C T : Finset (V × ℕ)} {A : Finset (Finset (V × ℕ))}
  {m t : ℕ} {q r : ℝ} {y : V → ℝ} {v : V}


/-- Project all members with distinct underlying vertices. Repetitions
after projection are counted with multiplicity. -/
def distinct (A : Finset (Finset (V × ℕ))) :=
  A.filter fun (T : Finset (V × ℕ)) => 2 ≤ T.card ∧ Set.InjOn (Prod.fst : V × ℕ → V) ↑T

def project (A : Finset (Finset (V × ℕ))) :=
  (distinct A).val.map fun T => T.image Prod.fst

theorem project_size (sizes : ∀ T ∈ A, T.card ≤ m) :
    ∀ J ∈ project A, 2 ≤ J.card ∧ J.card ≤ m := by
  intro J e
  obtain ⟨T,b,rfl⟩ := Multiset.mem_map.mp e
  obtain ⟨h,lo,inj⟩ := mem_filter.mp (show T ∈ distinct A from b)
  rw [card_image_of_injOn inj]
  exact ⟨lo,sizes T h⟩

theorem distinct_best (m : ℕ) (C : Finset (V × ℕ)) (I : Finset V) :
    Set.InjOn (Prod.fst : V × ℕ → V) ↑(I.image (best m C)) := by
  intro a e b h eq
  obtain ⟨x,_,rfl⟩ := mem_image.mp e
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  rw [fst_best,fst_best] at eq
  rw [eq]

theorem underlying (m : ℕ) (C : Finset (V × ℕ)) (I : Finset V) :
    (I.image (best m C)).image Prod.fst = I := by
  rw [image_image]
  rw [show Prod.fst ∘ best m C = id from funext (fst_best m C),image_id]

theorem local_bound (pos : 0 < m) (sub : C ⊆ tokens m X)
    (cover : ∀ E ∈ heavy G m (tokens m X), E ⊆ C → ∃ T ∈ A, 2 ≤ T.card ∧ T ⊆ E) :
    LocalBound G X (project A) m (weight m C) := by
  refine ⟨pos,fun v _ => weight_range sub v,?_⟩
  intro I _ leg len
  let J := I.filter fun v => (fibre C v).Nonempty
  let E := J.image (best m C)
  have j : J ⊆ I := filter_subset _ _
  have chosen : E ⊆ C := by
    intro a k
    obtain ⟨x,b,rfl⟩ := mem_image.mp k
    exact (winner (mem_filter.mp b).2 m).1
  have eq : ∑ a ∈ E, val m a = ∑ v ∈ I, weight m C v := by
    rw [show E = J.image (best m C) from rfl,sum_image (best_inj m C).injOn]
    refine sum_subset j ?_
    intro v k n
    exact missing m (fun b => n (mem_filter.mpr ⟨k,b⟩))
  by_contra! big
  have inn : E ∈ heavy G m (tokens m X) := by
    have e : E.image Prod.fst = J := underlying _ _ _
    exact mem_heavy.mpr ⟨chosen.trans sub,card_image_le.trans ((card_le_card j).trans len),
      distinct_best _ _ _,by rw [e]; exact leg.1.mono j,by rwa [eq]⟩
  obtain ⟨T,k,lo,c⟩ := cover E inn chosen
  have b : T ∈ distinct A := mem_filter.mpr ⟨k,lo,(distinct_best m C J).mono (coe_subset.mpr c)⟩
  exact leg.2 _ (Multiset.mem_map_of_mem _ b)
    ((image_subset_image (f:=Prod.fst) c).trans (by rw [underlying]; exact j))
end
end AHC.Tokens
