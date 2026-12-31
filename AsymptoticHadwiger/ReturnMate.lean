import AsymptoticHadwiger.JoinedGain
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {l : ℕ}
namespace ContactData
variable (a : ContactData p d z δ L C P W J k f n x i h q u l)
include a
variable {g' : ℕ → ℕ} {m : ℕ}
variable (r : ReturnLine p d L J W T (f n) u i g' m)
include r


theorem full_mate (cover : CoversAt L P (f 0) u)
    (extra : Additional p d (z^120) C (P ∪ T) v) (inc : profileLe L (f n) v) :
    ∀ j ∈ d.A, ∃ t ∈ insert v (P ∪ T), d.G.Adj t j := by
  have path := a.comp.setup.first
  have prof := a.comp.setup.rules
  intro j lab
  by_cases hit : ∃ t ∈ P, d.G.Adj t j
  · obtain ⟨t,m,e⟩ := hit
    exact ⟨t,mem_insert_of_mem (mem_union_left _ m),e⟩
  push Not at hit
  have miss : j ∈ misses d P := ⟨lab,hit⟩
  obtain ⟨e,h,l,b⟩ := path.private_miss miss
  rcases mem_insert.mp h with g|g
  · subst e
    have ad := path.line.inside 0 (Nat.zero_le _)
    have bad : f 0 ∈ exceptional d p.q (z^120) j :=
      by_contra fun t => hit _ ad (path.actual _ lab _ ad l t)
    have uc := a.comp.sub (mem_union_right _ (mem_insert_self _ _))
    exact ⟨u,mem_insert_of_mem (mem_union_right _ r.finish),
      prof.actual u uc j (cover j ⟨l,b⟩) (avoids (a.good u (mem_insert_self _ _))
        lab ⟨_,ad,bad⟩)⟩
  obtain rfl := mem_singleton.mp g
  exact ⟨v,mem_insert_self _ _,extra.actual prof path subset_union_left miss (inc _ l)⟩

theorem not_covers (s : EndSpace p d z δ L C P J k f n) (hs : δ ≤ 1/100)
    (size : k = ⌈6/δ⌉₊) (supply : MateSupply p d L C z)
    (few : (2:ℝ)^(k+k) ≤ z) : ¬CoversAt L P (f 0) u := by
  intro cover
  have c := a.comp.setup
  have path := c.first
  obtain ⟨F,U,space,ext⟩ := s.space
  have len := r.small c.rate c.pos hs
  rw [← size] at len
  have sub : P.card ≤ k := (Nat.le_add_right _ _).trans c.small
  have small := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    ((card_union_le P T).trans (Nat.add_le_add sub len))).trans few
  have bp := path.line.inside n le_rfl
  obtain ⟨Y,inside,high,ok⟩ := supply _ (c.sub bp)
  have empty : ((∅ : Names).card:ℝ) ≤ z^800 := by simp; positivity
  obtain ⟨t,m,_,extra⟩ := space.additional ext (a.initial_sample r) small inside c.rules.sub high empty
  obtain ⟨edge,eq,inc⟩ := ok t m
  have joined := (parity_sides path.line path.eq).joined.common
    (parity_sides r.path r.eq).joined bp r.start
  obtain ⟨I,ss,ind,weight⟩ := a.join_gain r s
  have b := s.tests.full ext s.room extra.sample
    (joined.add (mem_union_left _ bp) edge) (a.full_mate r cover extra inc)
    (ss.trans (subset_insert _ _)) ind
  rw [sum_insert extra.out,eq,add_comm] at b
  exact weight.not_ge b.le

end ContactData
end
end AHC.State.Sample
