import AsymptoticHadwiger.MissEstimates
import AsymptoticHadwiger.Contacts
import AsymptoticHadwiger.Numbering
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


def parity (f : ℕ → ℕ) (n k : ℕ) :=
  ((range (n+1)).filter (fun i => i%2 = k)).image f

theorem in_parity : x ∈ parity f n k ↔ ∃ i ≤ n, i%2 = k ∧ f i = x := by
  simp [parity,and_assoc]

theorem parity_ind (l : Line G P f n) (k : ℕ) : G.IsIndepSet ↑(parity f n k) := by
  intro x hx y hy _ e
  obtain ⟨i,m,a,rfl⟩ := in_parity.mp hx
  obtain ⟨j,u,b,rfl⟩ := in_parity.mp hy
  have := (l.adj i m j u).mp e
  omega

theorem parity_sides (l : Line G P f n) (eq : vertices f n = P) :
    TwoSides G P (parity f n 0) (parity f n 1) := by
  refine ⟨eq ▸ l.joined,?_,?_,parity_ind l _,parity_ind l _⟩
  · rw [← eq]
    ext x
    simp only [mem_union,in_parity,mem_vertices]
    constructor
    · rintro (⟨i,m,_,e⟩|⟨i,m,_,e⟩) <;> exact ⟨i,m,e⟩
    rintro ⟨i,m,e⟩
    by_cases h : i%2 = 0
    · exact Or.inl ⟨i,m,h,e⟩
    exact Or.inr ⟨i,m,by omega,e⟩
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨i,m,u,rfl⟩ := in_parity.mp a
  obtain ⟨j,t,v,e⟩ := in_parity.mp b
  have := l.inj j t i m e
  omega

structure FirstPath (d : Data) (q y : ℝ) (L : ℕ → ℕ → Prop) (P : Names)
    (f : ℕ → ℕ) (n : ℕ) (w : ℕ → ℝ) (r : ℝ) : Prop where
  line : Line d.G P f n
  eq : vertices f n = P
  len : 0 < n
  left : Marked L P (f 0)
  right : Marked L P (f n)
  growth : Growth d.G P w L r
  sample : Sampled d q y P
  full : ∀ i ∈ d.A, ∃ x ∈ P, L i x
  actual : ∀ i ∈ d.A, ∀ x ∈ P, L i x → x ∉ exceptional d q y i → d.G.Adj x i

variable {w : ℕ → ℝ}

theorem FirstPath.private_miss (p : FirstPath d q y L P f n w r) (m : i ∈ misses d P) :
    ∃ u ∈ ({f 0,f n} : Names), L i u ∧ ∀ x ∈ P, L i x → x = u := by
  obtain ⟨x,t,c⟩ := p.full i m.1
  rw [← p.eq] at t
  obtain ⟨j,u,rfl⟩ := mem_vertices.mp t
  have hyp := (p.line.number p.growth p.len p.left p.right).toHyp
  obtain ⟨a,b,bn,ha,hb,ea,eb,first,kind⟩ := first_last hyp i ⟨j,u,c⟩
  change b ≤ n at bn
  have an := (first j u c).1.trans u
  change L i (f a) at ha
  change L i (f b) at hb
  have e := parity_sides p.line p.eq
  have sub : parity f n 0 ⊆ P := e.cover ▸ subset_union_left
  have one := p.sample.separate _ sub e.even i m.1
  have exceptional_hit (k) (t : k ≤ n) (even : k%2 = 0) (l : L i (f k)) :
      f k ∈ parity f n 0 ∩ exceptional d q y i := by
    have s := p.line.inside k t
    exact mem_inter.mpr ⟨in_parity.mpr ⟨k,t,even,rfl⟩,by_contra fun ne =>
      m.2 _ s (p.actual i m.1 _ s l ne)⟩
  have eq := p.line.inj a an b bn (card_le_one.mp one _ (exceptional_hit a an ea ha)
    _ (exceptional_hit b bn eb hb))
  have at_end := (kind.resolve_left (by omega)).2
  change a = 0 ∨ a = n at at_end
  refine ⟨f a,by simp only [mem_insert,mem_singleton]; exact at_end.imp (congrArg f) (congrArg f),ha,?_⟩
  intro v h l
  rw [← p.eq] at h
  obtain ⟨k,t,rfl⟩ := mem_vertices.mp h
  have := first k t l
  exact congrArg f (by omega)
end
end AHC.State.Sample
