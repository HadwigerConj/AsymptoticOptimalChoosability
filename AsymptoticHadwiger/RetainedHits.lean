import AsymptoticHadwiger.RouteFirst
namespace AHC.State.Sample
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {q y : ℝ} {I J S B W : Names} {x v : ℕ} {E : Images} {R : ℕ}
variable {a b c h : ℝ}
variable {k m n : ℕ} {D : Finset Names} {A : Names} {g : ℝ}
open Real
variable {z : ℝ}
open AHC.Path
variable {C Z P T : Names} {G : SimpleGraph ℕ}

variable {i : ℕ}
open scoped Classical
variable {P' O' E' B' M : Names}
variable {L : ℕ → ℕ → Prop}
variable {f : ℕ → ℕ} {ends free : Names} {r : ℝ}

variable {J' : Set ℕ} {δ : ℝ} {w : ℕ → ℝ}
variable {H Y : Names} {cost : ℝ}

variable {j u : ℕ}


/-- If the first and last contacts of every label survive a deletion,
an active label actually missed by the remainder is private at an end. -/
theorem FirstPath.retained_miss (path : FirstPath d q y L P f n w r)
    (keep : ∀ i ≤ n, Private (fun j => L j ∘ f) 0 (i+1) i ∨
        Private (fun j => L j ∘ f) i (n+1) i → f i ∈ S)
    (miss : i ∈ misses d S) :
    ∃ u ∈ ({f 0,f n} : Names), u ∈ S ∧ PrivateAt L P u i := by
  obtain ⟨x,t,c⟩ := path.full i miss.1
  rw [← path.eq] at t
  obtain ⟨j,u,rfl⟩ := mem_vertices.mp t
  have hyp := (path.line.number path.growth path.len path.left path.right).toHyp
  obtain ⟨a,b,bn,ha,hb,ea,eb,first,kind⟩ := first_last hyp i ⟨j,u,c⟩
  change b ≤ n at bn
  have an := (first j u c).1.trans u
  change L i (f a) at ha
  change L i (f b) at hb
  have left : f a ∈ S := by
    refine keep a an (Or.inl ⟨i,ha,?_⟩)
    intro k hk l
    have := mem_Ico.mp hk
    exact le_antisymm (by omega) (first k (show k ≤ n by omega) l).1
  have right : f b ∈ S := by
    refine keep b bn (Or.inr ⟨i,hb,?_⟩)
    intro k hk l
    have := mem_Ico.mp hk
    exact le_antisymm (first k (show k ≤ n by omega) l).2 (by omega)
  have e := parity_sides path.line path.eq
  have sub : parity f n 0 ⊆ P := e.cover ▸ subset_union_left
  have one := path.sample.separate _ sub e.even i miss.1
  have bad (k) (t : k ≤ n) (even : k%2 = 0) (l : L i (f k)) (h : f k ∈ S) :
      f k ∈ parity f n 0 ∩ exceptional d q y i :=
    mem_inter.mpr ⟨in_parity.mpr ⟨k,t,even,rfl⟩,by_contra fun ne =>
      miss.2 _ h (path.actual i miss.1 _ (path.line.inside _ t) l ne)⟩
  have eq := path.line.inj a an b bn (card_le_one.mp one _ (bad a an ea ha left)
    _ (bad b bn eb hb right))
  have atEnd := (kind.resolve_left (by omega)).2
  change a = 0 ∨ a = n at atEnd
  refine ⟨f a,by simp only [mem_insert,mem_singleton]; exact atEnd.imp (congrArg f) (congrArg f),
    left,ha,?_⟩
  intro v h l
  rw [← path.eq] at h
  obtain ⟨k,t,rfl⟩ := mem_vertices.mp h
  have := first k t l
  exact congrArg f (by omega)

theorem FirstPath.reconnected_full (path : FirstPath d p.q y L P f n w r)
    (prof : ProfileRules p d y C L) (tc : T ⊆ C)
    (sub : S ⊆ P) (keep : ∀ i ≤ n, Private (fun j => L j ∘ f) 0 (i+1) i ∨
        Private (fun j => L j ∘ f) i (n+1) i → f i ∈ S)
    (safe : ∀ u ∈ T, u ∉ exceptions d p.q y P)
    (cover : ∀ u ∈ ({f 0,f n} : Names), ∀ i, PrivateAt L P u i → ∃ x ∈ T, L i x) :
    ∀ i ∈ d.A, ∃ x ∈ S ∪ T, d.G.Adj x i := by
  intro i lab
  by_cases e : ∃ x ∈ S, d.G.Adj x i
  · obtain ⟨x,m,h⟩ := e
    exact ⟨x,mem_union_left _ m,h⟩
  push Not at e
  obtain ⟨u,m,h,l⟩ := path.retained_miss (i:=i) keep ⟨lab,e⟩
  have bad : u ∈ exceptional d p.q y i :=
    by_contra fun k => e u h (path.actual i lab u (sub h) l.1 k)
  obtain ⟨x,b,a⟩ := cover u m i l
  exact ⟨x,mem_union_right _ b,prof.actual _ (tc b) _ a (avoids (safe x b) lab ⟨u,sub h,bad⟩)⟩
end
end AHC.State.Sample
