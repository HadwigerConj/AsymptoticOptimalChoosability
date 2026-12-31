import AsymptoticHadwiger.LocalLine

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

variable {P Q : Finset V} {f : ℕ → V}

theorem Steps.reach (p : Steps F U n v w) (h : v ∈ U) (b : w ∈ U) :
    (F.induce U).Reachable ⟨v,h⟩ ⟨w,b⟩ := by
  induction p with
  | nil => exact .rfl
  | @cons v x u m a e p ih =>
    have l := p.start b
    have adj : (F.induce U).Adj ⟨v,h⟩ ⟨x,l⟩ := e
    exact adj.reachable.trans (ih l b)

structure Fan (F : SimpleGraph V) (U : Set V) (x : V) (P : Finset V) (t : ℕ) : Prop where
  root : x ∈ P
  sub : ∀ v ∈ P, v ∈ U
  paths : ∀ v ∈ P, ∃ n, Steps F (↑P : Set V) n x v
  small : ∀ v r (Q : Finset V), Q ⊆ P → (∀ w ∈ Q, ∃ n ≤ r, Steps F U n v w) →
    Q.card ≤ t * (2*r+1)

theorem Fan.connected (h : Fan F U x P t) : (F.induce (↑P : Set V)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x,h.root⟩,?_⟩
  intro w
  obtain ⟨_,p⟩ := h.paths w w.property
  exact p.reach h.root w.property

theorem Fan.single (F : SimpleGraph V) (a : x ∈ U) : Fan F U x {x} 1 := by
  constructor
  · exact mem_singleton_self _
  · intro v m
    rwa [mem_singleton.mp m]
  · intro v m
    rw [mem_singleton.mp m]
    exact ⟨0,.nil⟩
  · intro _ r Q h _
    have l := card_le_card h
    rw [card_singleton] at l
    omega

variable [DecidableEq V]

theorem Fan.union (h : Fan F U x P t) (g : Fan F U x Q s) :
    Fan F U x (P ∪ Q) (t+s) := by
  constructor
  · exact mem_union_left _ h.root
  · intro v b
    exact (mem_union.mp b).elim (h.sub v) (g.sub v)
  · intro v b
    rcases mem_union.mp b with a|a
    · obtain ⟨n,p⟩ := h.paths v a
      exact ⟨n,p.mono (fun _ m => mem_union_left Q m)⟩
    obtain ⟨n,p⟩ := g.paths v a
    exact ⟨n,p.mono (fun _ m => mem_union_right P m)⟩
  · intro v r S sub near
    have l : S ⊆ (S ∩ P) ∪ (S ∩ Q) := by
      intro w m
      exact mem_union.mpr ((mem_union.mp (sub m)).imp (fun b => mem_inter.mpr ⟨m,b⟩)
        (fun b => mem_inter.mpr ⟨m,b⟩))
    rw [add_mul]
    exact (card_le_card l).trans ((card_union_le _ _).trans
      (Nat.add_le_add (h.small v r _ inter_subset_right (fun w m => near w (mem_inter.mp m).1))
        (g.small v r _ inter_subset_right (fun w m => near w (mem_inter.mp m).1))))

theorem Line.fan (h : Line F U m f) (pos : 0 < m)
    (short : ∀ n, Steps F U n (f 0) (f m) → m ≤ n) :
    Fan F U (f 0) (body m f) 1 := by
  have b : Line F (↑(body m f) : Set V) m f :=
    ⟨fun _ l => mem_image_of_mem f (mem_range.mpr l),h.edge⟩
  refine ⟨b.inside _ pos,?_,?_,?_⟩
  · intro v a
    obtain ⟨i,s,rfl⟩ := mem_image.mp a
    exact h.inside _ (mem_range.mp s)
  · intro v a
    obtain ⟨i,s,rfl⟩ := mem_image.mp a
    exact ⟨i,b.left (mem_range.mp s).le⟩
  · intro v r Q s near
    rw [one_mul]
    exact h.body_size short s near

theorem spoke (a : x ∈ U) (out : y ∉ U) (reach : ∃ n, Steps F U n x y) :
    ∃ P, Fan F U x P 1 ∧ ∃ v ∈ P, F.Adj v y := by
  classical
  obtain ⟨f,h,b,c⟩ := (Nat.find_spec reach).line
  have short : ∀ n, Steps F U n (f 0) (f (Nat.find reach)) → Nat.find reach ≤ n := by
    rw [b,c]
    exact fun _ p => Nat.find_min' reach p
  have pos : 0 < Nat.find reach := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,b] at c
    exact out (c ▸ a)
  have fan := h.fan pos short
  rw [b] at fan
  have lt : Nat.find reach - 1 < Nat.find reach := by omega
  have e := h.edge _ lt
  rw [Nat.sub_add_cancel pos,c] at e
  exact ⟨_,fan,_,mem_image_of_mem f (mem_range.mpr lt),e⟩

end
end AHC.Local
