import AsymptoticHadwiger.RealiseProfiles

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}

structure EndSpace (p : Params) (d : Data) (z δ : ℝ) (L : ℕ → ℕ → Prop)
    (C P : Names) (J : Set ℕ) (k : ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop where
  setup : LightSetup p d (z^120) δ L C P J k f n
  size : P.card + 2 ≤ k
  few : (2:ℝ)^(P.card+3) ≤ z
  tests : TestBounds p (z^120) z
  room : Room p
  space : ∃ F U, SamplingSpace p U z ∧ Extremal p F U d

namespace EndSpace
variable (s : EndSpace p d z δ L C P J k f n)
include s

theorem joint (w : ManyCopies L W (z^900)) (wc : W ⊆ C)
    (m : x ∈ W) (l : v ∈ W) :
    ∃ a ∈ W, ∃ b ∈ W, (∀ j, L j x ↔ L j a) ∧ (∀ j, L j v ↔ L j b) ∧
      Sampled d p.q (z^120) (insert a (insert b P)) ∧
      Growth d.G (insert a (insert b P)) (rounded p d) L (p.L-1) := by
  obtain ⟨F,U,space,vld⟩ := s.space
  have e := s.setup
  obtain ⟨a,c,b,h,i,j,r⟩ := w.realise_pair space vld e.first.sample s.few
    (wc.trans e.rules.sub) m l
  have bound := (card_insert_le a (insert b P)).trans
    ((Nat.add_le_add_right (card_insert_le _ _) 1).trans s.size)
  exact ⟨a,c,b,h,i,j,r,e.rules.effective_growth s.tests vld s.room
    (by linarith only [e.pos,e.rate]) r (insert_subset (wc c) (insert_subset (wc h) e.sub))
    e.pat e.safe bound⟩

theorem chain (w : ManyCopies L W (z^900)) (wc : W ⊆ C)
    (cl : ∀ a ∈ W, ∀ b ∈ W, Sampled d p.q (z^120) (insert a (insert b P)) →
      a = b ∨ d.G.Adj a b) (x) (m : x ∈ W) (v) (l : v ∈ W) :
    profileLe L x v ∨ profileLe L v x := by
  obtain ⟨a,c,b,h,i,j,r,g⟩ := s.joint w wc m l
  by_contra! bad
  unfold profileLe at bad
  push Not at bad
  obtain ⟨⟨u,ux,uv⟩,t,tv,tx⟩ := bad
  have ua := (i u).mp ux
  have ub := mt (j u).mpr uv
  rcases cl a c b h r with e|e
  · exact ub (e ▸ ua)
  exact g.different_profiles (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    ua ub ((j t).mp tv) (mt (i t).mpr tx) e

theorem largest (w : ManyCopies L W (z^900)) (wc : W ⊆ C)
    (odd : ∀ a ∈ W, reaches d.G a (parity f n 1))
    (miss : ∀ a ∈ W, ¬SharesAt L P (f 0) a) (ne : W.Nonempty) :
    ∃ u ∈ W, ∀ x ∈ W, endProfile L P (f n) x ⊆ endProfile L P (f n) u := by
  let H := endProfile L P (f n)
  obtain ⟨u,m,top⟩ := Finset.exists_maximalFor H W ne
  refine ⟨u,m,?_⟩
  intro x l
  obtain ⟨a,c,b,h,i,j,_,g⟩ := s.joint w wc m l
  have ua : H u = H a := by ext t; simp [H,endProfile,i]
  have xb : H x = H b := by ext t; simp [H,endProfile,j]
  have e : H a ⊆ H b ∨ H b ⊆ H a :=
    compare_at_end s.setup.first g (odd a c) (odd b h) (miss a c) (miss b h)
  rw [← ua,← xb] at e
  exact e.elim (top l) id

end EndSpace
end
end AHC.State.Sample
