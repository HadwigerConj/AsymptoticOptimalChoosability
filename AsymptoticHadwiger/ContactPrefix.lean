import AsymptoticHadwiger.ExtendEntry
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


theorem profile_boundary {G : SimpleGraph ℕ}
    (con : Joined G S) (m : v ∈ S) (inc : profileLe L v b)
    (bad : ∃ u ∈ S, ¬profileLe L u b) :
    ∃ W ⊆ S, Joined G W ∧ v ∈ W ∧ (∀ t ∈ W, profileLe L t b) ∧
      ∃ u ∈ S, u ∉ W ∧ reaches G u W ∧ ¬profileLe L u b := by
  let T := S.filter fun x => profileLe L x b
  obtain ⟨W,a,c,r⟩ := component G (show v ∈ T from mem_filter.mpr ⟨m,inc⟩)
  have sub : W ⊆ S := a.1.trans (filter_subset _ _)
  have all (x) (l : x ∈ W) : profileLe L x b := (mem_filter.mp (a.1 l)).2
  obtain ⟨u,g,h⟩ := bad
  obtain ⟨x,n,y,e,out,t⟩ := con.edge_out ⟨sub,fun s => h (all _ (s g))⟩ c
  exact ⟨W,sub,c,r,all,y,e,out,⟨x,n,t.symm⟩,
    fun l => out (a.2 _ n _ (mem_filter.mpr ⟨e,l⟩) t)⟩

/-- W is the part of the sample before the first new contact at u.
Taking a component suffices. -/
theorem Entry.prefix (e : Entry p d z L P R (f n) x i q v)
    (s : EndSpace p d z δ L C P J k f n) (pr : PrivateAt L P (f n) i)
    (rc : R ⊆ C) (reg : Region d R (z^945))
    (freq : ∀ j ∈ d.A, (contact L R j).Nonempty → z^945 ≤ (contact L R j).card)
    (inc : profileLe L v (f n)) (bad : ∃ u ∈ R, ¬profileLe L u (f n)) :
    ∃ W u, insert u W ⊆ R ∧ Joined d.G W ∧ v ∈ W ∧
      (∀ t ∈ W, profileLe L t (f n)) ∧ u ∉ W ∧ reaches d.G u W ∧
      ¬profileLe L u (f n) ∧ Disjoint (insert u W) (insert x P) ∧
      Sampled d p.q (z^120) (insert x P ∪ insert u W) ∧
      ∀ t ∈ insert u W, t ∉ blockedAt d p.q (z^120) P i := by
  obtain ⟨u,a,b⟩ := bad
  unfold profileLe at b
  push Not at b
  obtain ⟨l,h,n⟩ := b
  have card := freq l (s.setup.rules.active _ (rc a) _ h) ⟨u,mem_filter.mpr ⟨a,h⟩⟩
  obtain ⟨S,sub,m,con,⟨t,f⟩,dis,samp,safe⟩ := e.extend s pr reg (filter_subset _ _) card
  obtain ⟨g,w⟩ := mem_inter.mp f
  obtain ⟨W,j,k,o,c,y,l,r,b,d⟩ := profile_boundary con m inc
    ⟨t,g,fun h => n (h _ (mem_filter.mp w).2)⟩
  have z := insert_subset l j
  exact ⟨W,y,z.trans sub,k,o,c,r,b,d,dis.mono_left z,
    samp.mono (union_subset_union_right z),fun _ h => safe _ (z h)⟩

end
end AHC.State.Sample
