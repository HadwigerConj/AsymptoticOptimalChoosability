import AsymptoticHadwiger.Private

namespace AHC.Path
open Finset
variable {ι : Type} {G : SimpleGraph ℕ} {S U : Finset ℕ} {n : ℕ} {f : ℕ → ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ}

theorem Joined.image (j : Joined (G.comap f) S) : Joined G (S.image f) := by
  induction j with
  | single x => rw [image_singleton]; exact .single _
  | add _ hx e ih =>
    rw [image_insert]
    exact .add ih (mem_image_of_mem f hx) e

/-- Transfer growth from the original graph to the path coordinates.
The numbering need only be injective on the path. -/
def Line.number (l : Line G U f n) (h : Growth G U w hit r) (len : 0 < n)
    (left : Marked hit U (f 0)) (right : Marked hit U (f n)) : Network ι where
  G := G.comap f
  U := Ico 0 (n+1)
  n := n
  w := w ∘ f
  hit j := hit j ∘ f
  r := r
  factor := h.factor
  len := len
  contains := Subset.rfl
  positive i hi := h.positive _ (l.inside i (by have := mem_Ico.mp hi; omega))
  path := l.adj
  left := by
    obtain ⟨a,m,u⟩ := left
    refine ⟨a,m,fun i hi p => ?_⟩
    have le : i ≤ n := by have := mem_Ico.mp hi; omega
    exact l.inj i le 0 (Nat.zero_le _) (u _ (l.inside i le) p)
  right := by
    obtain ⟨a,m,u⟩ := right
    refine ⟨a,m,fun i hi p => ?_⟩
    have le : i ≤ n := by have := mem_Ico.mp hi; omega
    exact l.inj i le n le_rfl (u _ (l.inside i le) p)
  growth := by
    intro T sub j a seen I it ind miss
    have le (i) (hi : i ∈ T) : i ≤ n := by have := mem_Ico.mp (sub hi); omega
    have inj : Set.InjOn f (↑T : Set ℕ) := fun i hi k hk => l.inj _ (le i hi) _ (le k hk)
    have s : T.image f ⊆ U := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact l.inside i (le i hi)
    obtain ⟨i,hi,ha⟩ := seen
    have independent : G.IsIndepSet ↑(I.image f) := by
      intro x hx y hy ne edge
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      exact ind hv hu (fun e => ne (congrArg f e)) edge
    have av (x) (hx : x ∈ I.image f) : ¬ hit a x := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact miss v hv
    have b := h.grow _ s j.image a ⟨_,mem_image_of_mem f hi,ha⟩ _
      (image_subset_image it) independent av
    rw [sum_image (inj.mono (show (I : Set ℕ) ⊆ T from it)),sum_image inj] at b
    exact b

end AHC.Path
