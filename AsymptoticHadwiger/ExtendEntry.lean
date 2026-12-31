import AsymptoticHadwiger.BeyondEnd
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


/-- To find the first new contact it suffices to sample up to a single
prescribed set in a piece, adjoining the fixed entry vertex. -/
theorem Entry.extend (e : Entry p d z L P R (f n) x i q v)
    (s : EndSpace p d z δ L C P J k f n)
    (pr : PrivateAt L P (f n) i)
    (reg : Region d R (z^945)) (sub : T ⊆ R) (big : z^945 ≤ (T.card:ℝ)) :
    ∃ S ⊆ R, v ∈ S ∧ Joined d.G S ∧ (S ∩ T).Nonempty ∧
      Disjoint S (insert x P) ∧ Sampled d p.q (z^120) (insert x P ∪ S) ∧
      ∀ t ∈ S, t ∉ blockedAt d p.q (z^120) P i := by
  let Z := blockedAt d p.q (z^120) P i
  obtain ⟨F,U,sp,ext⟩ := s.space
  have one : 1 ≤ z := by linarith only [sp.large]
  have pos := zero_lt_one.trans_le one
  have loss : z^940 + (Z.card:ℝ) ≤ z^945 := by
    have bound : (Z.card:ℝ) ≤ z^800 := s.blocked pr
    linarith only [bound,pow_le_pow_right₀ one (by decide : 800 ≤ 940),
      power_gap sp.large (by decide : 940 < 945) (by norm_num : (2:ℝ) ≤ 3000)]
  have sz : (insert v (insert x P)).card ≤ P.card+3 := by
    have := card_insert_le v (insert x P)
    have := card_insert_le x P
    omega
  have few := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) sz).trans s.few
  have len : (({v} : Names).card:ℝ) ≤ z^2 := by
    rw [card_singleton,Nat.cast_one]; exact one_le_pow₀ one
  have high (j) (_ : j ∈ ({v} : Names)) (X) (m : X ∈ ({T \ Z} : Finset Names)) :
      X ⊆ R \ Z ∧ z^940 ≤ (X.card:ℝ) := by
    rw [mem_singleton.mp m]
    exact ⟨fun a b => mem_sdiff.mpr ⟨sub (mem_sdiff.mp b).1,(mem_sdiff.mp b).2⟩,
      by linarith only [loss,big,after_delete T Z]⟩
  obtain ⟨S,joint,dis,get⟩ := sample_many (W':=fun _ => R \ Z) (D':=fun _ => {T \ Z})
    sp.large ext sp.nonneg sp.rho sp.rank sp.order e.sample few len
    (fun _ _ => reg.delete (by positivity) loss) high
    (fun _ _ => by rw [card_singleton,Nat.cast_one]; exact one_le_pow₀ one)
  obtain ⟨W,a,w,_⟩ := get v (mem_singleton_self _)
  have h := w.adjoin (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨e.mem,e.clean⟩))
  refine ⟨W ∪ {v},h.sub.trans sdiff_subset,mem_union_right _ (mem_singleton_self _),
    h.joined,?_,?_,joint.mono ?_,fun t m => (mem_sdiff.mp (h.sub m)).2⟩
  · obtain ⟨t,m⟩ := h.hit _ (mem_singleton_self _)
    exact ⟨t,mem_inter.mpr ⟨(mem_inter.mp m).2,(mem_sdiff.mp (mem_inter.mp m).1).1⟩⟩
  · refine disjoint_union_left.mpr ⟨dis.symm.mono a (subset_insert _ _),?_⟩
    exact disjoint_singleton_left.mpr e.fresh
  exact union_subset ((subset_insert _ _).trans subset_union_left)
    (union_subset (a.trans subset_union_right)
      (singleton_subset_iff.mpr (mem_union_left _ (mem_insert_self _ _))))

end
end AHC.State.Sample
