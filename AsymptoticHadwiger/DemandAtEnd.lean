import AsymptoticHadwiger.TestEndPairs
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
variable {N Z M Y H : Names} {pieces : Finset Names} {σ : ℕ → ℕ}
namespace Frame
variable (r : Frame p d z δ L C D B P κ f n)
include r

theorem demand {E : Finset Names}
    (pair : PairTests p d Y E (z^300)) (yc : Y ⊆ C)
    (seen : ∀ v ∈ Y, ∀ j, L j (f n) → L j v) :
    ((Sample.profile d L (f n)).card:ℝ) + Y.card / p.L ≤ p.t + z^950 := by
  obtain ⟨_,_,sp,ext⟩ := r.space.space
  have fam := r.space.setup.rules.family yc
    (show Sample.profile d L (f n) ⊆ d.A from filter_subset _ _) pair.few
    (fun v m j a => seen v m j (mem_filter.mp a).2)
  have h : 2 ≤ p.L := by linarith only [r.space.setup.rate,r.space.setup.pos]
  exact le_trans (add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg Y.card)
    (by norm_num : (0:ℝ) < 2) h) _) (family_size sp ext fam).1

theorem left_family (near : ∀ x ∈ A,
    Near p d z L C P (reversePath f n) n x ∧ CoversAt L P (f 0) x)
    (many : ManyCopies L A (z^900)) : LeftFamily p d (z^120) L P A f n := by
  have sub : A ⊆ C := fun _ h => (near _ h).1.1
  have cl (x) (m : x ∈ A) (v) (h : v ∈ A)
      (q : Sampled d p.q (z^120) (insert x (insert v P))) : x = v ∨ d.G.Adj x v := by
    by_cases e : x = v
    · exact .inl e
    exact .inr (r.reverse.full_pair (j:=0) (near _ m).1 (near _ h).1 e
      (by simpa [reversePath] using (near _ m).2) (.inl q))
  have full (v) (m : v ∈ A) : FullAt d.G L P (f 0) (f 1) v := by
    refine ⟨(near _ m).2,?_⟩
    simpa only [reversePath,Nat.sub_self,Nat.sub_sub_self r.path.len] using
      (near _ m).1.2.2.2.2
  refine ⟨full,disjoint_left.mpr (fun _ a h => (near _ h).1.2.1 a),?_,cl,
    r.space.chain many sub cl⟩
  intro v m
  have a := (near v m).1
  exact r.space.adjacent_first r.mates a.1 a.2.1 a.2.2.1 (full v m)

end Frame
end
end AHC.State.Sample
