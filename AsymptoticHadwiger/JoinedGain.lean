import AsymptoticHadwiger.ReturnLine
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


theorem disjoint_line : Disjoint P (T.erase (f n)) :=
  a.dis.symm.mono (subset_insert _ _) r.beyond

theorem join_gain (s : EndSpace p d z δ L C P J k f n) :
    ∃ I ⊆ P ∪ T, d.G.IsIndepSet ↑I ∧
      (∑ t ∈ P ∪ T, rounded p d t) + rounded p d (f n) < 2*∑ t ∈ I, rounded p d t := by
  have c := a.comp.setup.first
  have left := parity_sides c.line c.eq
  have right := parity_sides r.path r.eq
  obtain ⟨el,_,_⟩ := c.line.ends c.eq c.len c.growth c.left c.right
  obtain ⟨er,_,_⟩ := r.path.ends r.eq r.len r.gr r.left r.right
  have even : n%2 = 0 := even_length (c.line.number c.growth c.len c.left c.right).toHyp
  have even' : m%2 = 0 := even_length (r.path.number r.gr r.len r.left r.right).toHyp
  have del : Joined d.G (T.erase (f n)) := by
    rw [← r.first]; exact er.left.delete er.joined
  have ne : g' m ≠ f n := by rw [← r.first]; exact er.diff.symm
  exact left.join_gain c.growth (in_parity.mpr ⟨n,le_rfl,even,rfl⟩)
    (el.right.delete el.joined) (in_parity.mpr ⟨0,Nat.zero_le _,rfl,rfl⟩) el.diff c.left
    right (a.comp.setup.rate ▸ r.gr) (in_parity.mpr ⟨0,Nat.zero_le _,rfl,r.first⟩) del
    (in_parity.mpr ⟨m,le_rfl,even',rfl⟩) ne r.right (a.disjoint_line r)
    (fun _ h _ b => a.off s _ (mem_insert_of_mem h) _ (r.beyond b))

theorem initial_sample : Sampled d p.q (z^120) (P ∪ T) := by
  have bp := a.comp.setup.first.line.inside n le_rfl
  have sub : P ⊆ insert x P ∪ insert u W := (subset_insert _ _).trans subset_union_left
  exact a.comp.sample.mono
    (union_subset sub (r.sub.trans (insert_subset (sub bp) subset_union_right)))

end ContactData
end
end AHC.State.Sample
