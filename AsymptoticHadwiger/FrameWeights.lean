import AsymptoticHadwiger.MinimumFrame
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

theorem map (q : Replica p d L P σ) (into : P.image σ ⊆ C)
    (sample : Sampled d p.q (z^120) (P.image σ)) :
    Frame p d z δ L C D B (P.image σ) κ (σ ∘ f) n := by
  have s := r.space
  have e := s.setup
  obtain ⟨_,_,_,ext⟩ := s.space
  have size := q.card Subset.rfl
  have path := e.first
  rw [← e.rate] at path
  have gr := e.rules.effective_growth s.tests ext s.room (by linarith only [e.rate,e.pos])
    sample into e.pat e.safe (size.le.trans ((Nat.le_add_right _ _).trans s.size))
  have a := q.first path Subset.rfl e.rules into sample gr
  rw [e.rate] at a
  have mn : MinimumOrder d p.q (z^120) L D (P.image σ) := by
    unfold MinimumOrder
    rw [size]
    exact r.min
  refine ⟨r.dom,⟨⟨e.rate,e.pos,e.rules,e.pat,e.safe,by rw [size]; exact e.small,into,a,?_⟩,
    by rw [size]; exact s.size,by rw [size]; exact s.few,s.tests,s.room,s.space⟩,
    mn,r.low.transport q,r.count⟩
  intro v m h
  exact ⟨a.full,fun T b => mn T (b.trans ((insert_subset m into).trans r.dom.sub)) (h.mono b)⟩

theorem profile (vc : v ∈ C) (out : v ∉ P) (sample : Sampled d p.q (z^120) (insert v P))
    (full : FullAt d.G L P (f n) (f (n-1)) v) : profileLe L (f n) v := by
  have a := r.path
  have b := (a.line.ends a.eq a.len a.growth a.left a.right).1
  have low := r.low.lower r.space.setup.sub b.joined a.full b.right vc out sample full
  obtain ⟨i,pr⟩ := a.right
  have edge := r.space.adjacent r.mates vc out sample ⟨i,pr,full.1 i pr⟩ full.2
  have gr := r.space.growth vc sample
  intro j m
  by_contra no
  have vm : v ∈ insert v P := mem_insert_self _ _
  have le := le_mul_of_one_le_left (gr.positive _ vm).le gr.factor.le
  exact (low.trans le).not_gt (gr.heavier vm (mem_insert_of_mem b.right.1) edge.symm no m)

end Frame
end
end AHC.State.Sample
