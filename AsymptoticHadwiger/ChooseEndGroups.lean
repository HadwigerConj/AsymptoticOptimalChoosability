import AsymptoticHadwiger.RetainedProfiles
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

theorem groups : ∃ A Y W H M, Kept p d z L C P A Y W H M f n := by
  let a (x) := Near p d z L C P (reversePath f n) n x ∧ CoversAt L P (f 0) x
  let b (x) := Near p d z L C P f n x ∧ CoversAt L P (f n) x
  let c (x) := Near p d z L C P f n x ∧ ¬CoversAt L P (f n) x
  let e (x) := x ∉ P ∧ reaches d.G x (parity f n 1) ∧ ¬SharesAt L P (f 0) x ∧
    SharesAt L P (f n) x ∧ ¬CoversAt L P (f n) x
  let K := takeLarge C κ z
  let X := discard C κ z
  let M := (X a ∪ X b) ∪ (X c ∪ X e)
  have h : K c ⊆ K e := by
    apply subset_kept
    rintro x _ ⟨q,no⟩
    exact ⟨q.2.1,⟨_,r.path.penultimate.1,(r.edge q).symm⟩,r.no_left q no,q.2.2.2.1,no⟩
  have keep (x) (m : x ∈ C) (k : x ∉ M)
      (q : EndCandidate d p.q (z^120) L P (f n) (f (n-1)) x) :
      x ∈ K b ∨ x ∈ K c := by
    by_cases v : CoversAt L P (f n) x
    · exact .inl (retain m (fun l => k (mem_union_left _ (mem_union_right _ l))) ⟨⟨m,q⟩,v⟩)
    exact .inr (retain m (fun l => k (mem_union_right _ (mem_union_left _ l))) ⟨⟨m,q⟩,v⟩)
  refine ⟨K a,K b,K e,K c,M,r.left_family (fun _ m => (kept m).2) (r.copies a),
    fun _ m => (kept m).1,r.copies a,?_,fun _ m => (kept m).2.2,
    ⟨fun _ m => (kept m).1,r.copies e,fun _ m => (kept m).2.2.1,
      fun _ m => (kept m).2.2.2.1,fun _ m => (kept m).2.2.2.2.1,
      fun _ m => (kept m).2.2.2.2.2⟩,
    ⟨h,r.copies c,fun _ m => (kept m).2.1.2.2.2.2⟩,r.loss_total a b c e,keep,?_⟩
  · intro x m
    exact (mem_union.mp m).elim (fun u => (kept u).2.1) (fun u => (kept u).2.1)
  intro v m k out touch s
  refine ⟨?_,?_,fun sh no off => retain m (fun l => k (mem_union_right _ (mem_union_right _ l)))
    ⟨out,touch,off,sh,no⟩⟩
  · intro full
    obtain ⟨i,pr⟩ := r.path.right
    exact retain m (fun l => k (mem_union_left _ (mem_union_right _ l)))
      ⟨⟨m,out,s,⟨i,pr,full.1 _ pr⟩,full.2⟩,full.1⟩
  intro full
  obtain ⟨i,pr⟩ := r.path.left
  apply retain m (fun l => k (mem_union_left _ (mem_union_left _ l)))
  refine ⟨⟨m,out,s,?_,?_⟩,full.1⟩
  · simp only [reversePath,Nat.sub_self]
    exact ⟨i,pr,full.1 _ pr⟩
  simpa only [reversePath,Nat.sub_self,Nat.sub_sub_self r.path.len] using full.2

end Frame
end
end AHC.State.Sample
