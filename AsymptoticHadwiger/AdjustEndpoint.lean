import AsymptoticHadwiger.MateReplica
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

def adjusted (d : Data) (z : ℝ) (C : Names) (κ : ℕ → Names) (O Z : Names) (a b : ℕ) :=
  (fixed d z C κ O a ∧ b = a) ∨ (¬fixed d z C κ O a ∧ b ∉ Z)

theorem start (loss : (Z.card:ℝ) ≤ z^800) :
    ∃ T g, Frame p d z δ L C D B T κ g n ∧
      g n = f n ∧ parity g n 1 = parity f n 1 ∧
      (∀ i, PrivateAt L P (f 0) i ↔ PrivateAt L T (g 0) i) ∧
      (∀ i, PrivateAt L P (f n) i ↔ PrivateAt L T (g n) i) ∧
      adjusted d z C κ (parity f n 1) Z (f 0) (g 0) ∧
      (∀ u ∈ T, u = g 0 ∨ u ∈ P.erase (f 0)) := by
  have l := r.path
  have b := (l.line.ends l.eq l.len l.growth l.left l.right).1
  by_cases a : fixed d z C κ (parity f n 1) (f 0)
  · refine ⟨P,f,r,rfl,rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,.inl ⟨a,rfl⟩,?_⟩
    exact fun u m => or_iff_not_imp_left.mpr fun n => mem_erase.mpr ⟨n,m⟩
  obtain ⟨v,ad,no,k,e,hit⟩ := r.pick_mate a loss
  let σ := changeEnd (f 0) v
  have q := r.mate_replica ad k e hit
  have stay (t) (h : t ≠ f 0) : σ t = t := if_neg h
  have j : σ (f 0) = v := if_pos rfl
  have sub : P.image σ ⊆ insert v P := by
    intro t m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    by_cases eq : x = f 0
    · rw [eq,j]
      exact mem_insert_self _ _
    rw [stay _ eq]
    exact mem_insert_of_mem h
  have w := r.map q (sub.trans (insert_subset ad.inside r.space.setup.sub)) (ad.sample.mono sub)
  refine ⟨P.image σ,σ ∘ f,w,stay _ b.diff.symm,?_,fun _ => (q.priv Subset.rfl b.left.1).symm,
    fun _ => (q.priv Subset.rfl b.right.1).symm,.inr ⟨a,by rw [Function.comp_apply,j]; exact no⟩,?_⟩
  · rw [Replica.parity_eq]
    exact image_congr (g:=id) (fun t m => stay _ (fun eq => l.odd_inside.2 (eq ▸ m))) |>.trans
      image_id
  intro t m
  obtain ⟨x,h,rfl⟩ := mem_image.mp m
  by_cases eq : x = f 0
  · exact .inl (congrArg σ eq)
  exact .inr (by rw [stay _ eq]; exact mem_erase.mpr ⟨eq,h⟩)

end Frame
end
end AHC.State.Sample
