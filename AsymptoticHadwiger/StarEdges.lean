import AsymptoticHadwiger.ReserveHistory
import AsymptoticHadwiger.MinorDegrees

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V ι R : Type} {D : Finset ι} {S U X : Finset V}
  {G J : SimpleGraph V} {k t n : ℕ} {σ ξ γ C ε : ℝ}
open Records
variable [DecidableEq V] {B : Finset V} {N : V → Finset V} {M : Finset (Finset V)}
variable {A F W D Y L : Finset V} {P : V → Finset V} {x y z : V} {a : V}

/-- A records a family of stars. For the star indexed by a, the
centre is head a and its charged edges go to the vertices of tip a. -/
structure Stars (U A : Finset V) (N : V → Finset V) (t : ℕ) (γ : ℝ) where
  head : V → V
  tip : V → Finset V
  inside : ∀ a ∈ A, N a ⊆ U
  centre : ∀ a ∈ A, head a ∈ N a
  leaves : ∀ a ∈ A, tip a ⊆ N a
  distinct : ∀ a ∈ A, head a ∉ tip a
  large : ∀ a ∈ A, (t:ℝ)^(1-γ) < (tip a).card
  unique : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → head a = head b → Disjoint (tip a) (tip b)

namespace Stars
variable (s : Stars U A N t γ)

def edge (x y : V) := ∃ a ∈ A, s.head a = x ∧ y ∈ s.tip a

def graph : SimpleGraph V where
  Adj x y := s.edge x y ∨ s.edge y x
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := by
    constructor
    intro x e
    obtain ⟨a,m,z,u⟩ := show s.edge x x from e.elim id id
    exact s.distinct a m (z.symm ▸ u)

omit [DecidableEq V] in
theorem support (x y : V) (e : s.graph.Adj x y) : x ∈ U := by
  rcases e with ⟨a,m,rfl,_⟩|⟨a,m,_,n⟩
  · exact s.inside _ m (s.centre _ m)
  exact s.inside _ m (s.leaves _ m n)

def empty (U : Finset V) (N : V → Finset V) (t : ℕ) (γ : ℝ) : Stars U ∅ N t γ where
  head := id
  tip := fun _ => ∅
  inside := by simp
  centre := by simp
  leaves := by simp
  distinct := by simp
  large := by simp
  unique := by simp

def restrict (sub : F ⊆ A) (inc : U ⊆ W) (agree : ∀ x ∈ F, P x = N x) :
    Stars W F P t γ where
  head := s.head
  tip := s.tip
  inside x m := by rw [agree x m]; exact (s.inside x (sub m)).trans inc
  centre x m := by rw [agree x m]; exact s.centre x (sub m)
  leaves x m := by rw [agree x m]; exact s.leaves x (sub m)
  distinct x m := s.distinct x (sub m)
  large x m := s.large x (sub m)
  unique x m y n := s.unique x (sub m) y (sub n)

def add (free : a ∉ A) (sub : N a ⊆ U) (m : x ∈ N a)
    (many : (t:ℝ)^(1-γ) < (missing s.graph (N a) x).card) :
    Stars U (insert a A) N t γ := by
  let head := Function.update s.head a x
  let tip := Function.update s.tip a (missing s.graph (N a) x)
  have hx : head a = x := Function.update_self _ _ _
  have tx : tip a = missing s.graph (N a) x := Function.update_self _ _ _
  have old (b : V) (bA : b ∈ A) : head b = s.head b :=
    Function.update_of_ne (fun e : b = a => free (e ▸ bA)) _ _
  have same (b : V) (bA : b ∈ A) : tip b = s.tip b :=
    Function.update_of_ne (fun e : b = a => free (e ▸ bA)) _ _
  have sep (b : V) (bA : b ∈ A) (eq : head a = head b) : Disjoint (tip a) (tip b) := by
    rw [hx,old b bA] at eq
    rw [tx,same b bA]
    exact disjoint_left.mpr fun y u v => (mem_filter.mp u).2.2
      (Or.inl ⟨b,bA,eq.symm,v⟩)
  refine ⟨head,tip,?_,?_,?_,?_,?_,?_⟩
  · intro b n
    rcases mem_insert.mp n with rfl|q
    · exact sub
    exact s.inside b q
  · intro b n
    rcases mem_insert.mp n with rfl|q
    · rw [hx]; exact m
    rw [old b q]
    exact s.centre b q
  · intro b n
    rcases mem_insert.mp n with rfl|q
    · rw [tx]; exact filter_subset _ _
    rw [same b q]
    exact s.leaves b q
  · intro b n
    rcases mem_insert.mp n with rfl|q
    · rw [hx,tx]
      exact fun e => (mem_filter.mp e).2.1 rfl
    rw [old b q,same b q]
    exact s.distinct b q
  · intro b n
    rcases mem_insert.mp n with rfl|q
    · rw [tx]; exact many
    rw [same b q]
    exact s.large b q
  intro b n c p ne eq
  rcases mem_insert.mp n with e|q <;> rcases mem_insert.mp p with f|r
  · exact (ne (e.trans f.symm)).elim
  · subst b
    exact sep c r eq
  · subst c
    exact (sep b q eq.symm).symm
  rw [old b q,old c r] at eq
  rw [same b q,same c r]
  exact s.unique b q c r ne eq
end Stars
end
end AHC.Levels
