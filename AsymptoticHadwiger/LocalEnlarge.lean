import AsymptoticHadwiger.LocalClusters

namespace AHC.Local
open Finset Coin
noncomputable section
open scoped Classical
variable {V ι β : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {r d l n t : ℕ} {D ζ : ℝ} {f : V → Finset V} {x y z : V} {H : Finset V}
  {L : V → Finset β} {A : Finset β}

/-- A full partition with bounded weak diameter. -/
structure Parts (G : SimpleGraph V) (d : ℕ) where
  part : V → Finset V
  mem : ∀ x, x ∈ part x
  same : ∀ x y, y ∈ part x → part x = part y
  short : ∀ x, Short G d (part x)

def Parts.Padded (P : Parts G d) (r : ℕ) (x : V) := ball G r x ⊆ P.part x

def grow (G : SimpleGraph V) (r : ℕ) (H : Finset V) := H.biUnion (ball G r)

theorem mem_grow : x ∈ grow G r H ↔ ∃ y ∈ H, Close G r y x := by
  simp [grow,mem_ball]

theorem Short.grow (h : Short G d H) (r : ℕ) : Short G (r+d+r) (Local.grow G r H) := by
  intro x m y n
  obtain ⟨u,a,b⟩ := mem_grow.mp m
  obtain ⟨v,c,e⟩ := mem_grow.mp n
  exact (b.symm.add (h _ a _ c)).add e

theorem Separated.meet (h : Separated G (2*r) d f)
    (m : z ∈ grow G r (f x)) (n : z ∈ grow G r (f y)) : f x = f y := by
  obtain ⟨u,a,b⟩ := mem_grow.mp m
  obtain ⟨v,c,e⟩ := mem_grow.mp n
  have s := h.same x u a
  have t := h.same y v c
  have l : Close G (2*r) u v := by rw [two_mul]; exact b.add e.symm
  rw [s,t]
  exact h.apart u v l (s ▸ (show (f x).Nonempty from ⟨u,a⟩))
    (t ▸ (show (f y).Nonempty from ⟨v,c⟩))

theorem Separated.enlarge (h : Separated G (2*r) d f) :
    ∃ P : Parts G (r+d+r), ∀ x, (f x).Nonempty → P.Padded r x := by
  have step (x : V) : ∃ H : Finset V, x ∈ H ∧ Short G (r+d+r) H ∧
      (H = {x} ∨ ∃ y, H = grow G r (f y)) ∧
      ∀ y, x ∈ grow G r (f y) → H = grow G r (f y) := by
    by_cases b : ∃ y, x ∈ grow G r (f y)
    · obtain ⟨y,m⟩ := b
      exact ⟨_,m,(h.diam y).grow r,.inr ⟨y,rfl⟩,fun z n => congrArg _ (h.meet m n)⟩
    refine ⟨{x},mem_singleton_self _,?_,.inl rfl,fun y m => (b ⟨y,m⟩).elim⟩
    intro y m z n
    rw [mem_singleton.mp m,mem_singleton.mp n]
    exact self
  choose part a k form eq using step
  have same (x y : V) (m : y ∈ part x) : part x = part y := by
    rcases form x with e|⟨u,e⟩
    · rw [e,mem_singleton] at m
      rw [m]
    rw [e] at m ⊢
    exact (eq y u m).symm
  refine ⟨⟨part,a,same,k⟩,?_⟩
  intro x m
  change ball G r x ⊆ part x
  rw [eq x x (mem_grow.mpr ⟨x,h.owner x m,self⟩)]
  exact fun _ b => mem_grow.mpr ⟨x,h.owner x m,mem_ball.mp b⟩

end
end AHC.Local
