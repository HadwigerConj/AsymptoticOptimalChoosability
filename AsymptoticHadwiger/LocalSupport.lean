import AsymptoticHadwiger.LocalParts

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {r d n : ℕ}
  {v w u : V} {A : Finset (Finset V)} {S T : Finset (ℕ × Finset V)}
  {x y : ℕ × Finset V} {P Q : Finset V}

/-- The value at v is determined by coins whose entire support lies in
the closed ball of radius b about v. -/
def Determined {ι α : Type} (F : SimpleGraph V) (b : ℕ) (I : Finset ι)
    (support : ι → Finset V) (f : Finset ι → V → α) : Prop :=
  ∀ v S T, S ⊆ I → T ⊆ I →
    (∀ i ∈ I, (∀ u ∈ support i, Close F b v u) → (i ∈ S ↔ i ∈ T)) → f S v = f T v

omit [Fintype V] in
theorem Takes.transfer (h : Takes F r A S w x)
    (short : ∀ P ∈ A, Short F d P) (a : Close F d v w)
    (s : S ⊆ slots n A)
    (same : ∀ i ∈ slots n A, (∀ u ∈ i.2, Close F (d+r+d) v u) → (i ∈ S ↔ i ∈ T)) :
    Takes F r A T w x := by
  suffices T ∩ slots (x.1+1) (near F r A w) = S ∩ slots (x.1+1) (near F r A w) from
    ⟨h.1,this.trans h.2⟩
  ext i
  rw [mem_inter,mem_inter]
  by_cases z : i ∈ slots (x.1+1) (near F r A w)
  · obtain ⟨b,u,m,g⟩ := mem_near.mp (mem_slots.mp z).2
    have e : i ∈ slots n A := by
      exact mem_slots.mpr ⟨lt_of_lt_of_le (mem_slots.mp z).1
        (mem_slots.mp (s h.2.mem.1)).1,b⟩
    rw [same i e (fun y hy => (a.add g).add (short _ b u m y hy))]
  simp [z]

theorem part_subset (short : ∀ P ∈ A, Short F d P)
    (s : S ⊆ slots n A)
    (same : ∀ i ∈ slots n A, (∀ u ∈ i.2, Close F (d+r+d) v u) → (i ∈ S ↔ i ∈ T)) :
    part F r A S v ⊆ part F r A T v := by
  intro w m
  obtain ⟨x,h,g⟩ := mem_part.mp m
  exact mem_part.mpr ⟨x,h.transfer short self s same,
    g.transfer short (short _ h.label v h.1 w g.1) s same⟩

theorem locality (short : ∀ P ∈ A, Short F d P) (n r : ℕ) :
    Determined F (d+r+d) (slots n A) Prod.snd (part F r A) := by
  intro v S T s t h
  exact Subset.antisymm (part_subset short s h)
    (part_subset short t fun i m a => (h i m a).symm)

end
end AHC.Local
