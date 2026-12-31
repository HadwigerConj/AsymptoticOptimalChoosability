import AsymptoticHadwiger.MinorOrder

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G J : SimpleGraph V} {P : V → Set V}
  {X D L S U : Finset V} {t n k : ℕ} {r ξ : ℝ} {x y : V}

def expand (D : Finset V) (P : V → Set V) (A : Set V) :=
  {v | ∃ x ∈ A, x ∈ D ∧ v ∈ P x}

theorem Represents.path (h : Represents G J D P) (s : ∀ x y, J.Adj x y → x ∈ D)
    {A : Set V} {i j : A} (p : (J.induce A).Reachable i j) :
    ∀ a b : expand D P A, i.val ∈ D → a.val ∈ P i.val → b.val ∈ P j.val →
      (G.induce (expand D P A)).Reachable a b := by
  have sub (v : A) (m : v.val ∈ D) : P v.val ⊆ expand D P A :=
    fun _ e => ⟨v.val,v.property,m,e⟩
  have same (v : A) (m : v.val ∈ D) (a b : expand D P A)
      (e : a.val ∈ P v.val) (f : b.val ∈ P v.val) :
      (G.induce (expand D P A)).Reachable a b :=
    ((h.1.connected v.val m).preconnected ⟨_,e⟩ ⟨_,f⟩).map (G.induceHomOfLE (sub v m)).toHom
  rw [SimpleGraph.reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact fun a b m => same i m a b
  | @tail j k _ edge ih =>
    intro a b m e f
    have w : J.Adj j.val k.val := edge
    have l := s _ _ w
    have q := s _ _ w.symm
    obtain ⟨v,z,u,t,g⟩ := h.2 _ l _ q w
    let c : expand D P A := ⟨v,sub j l z⟩
    let d : expand D P A := ⟨u,sub k q t⟩
    have hit : (G.induce (expand D P A)).Adj c d := g
    exact (ih a c m e z).trans (hit.reachable.trans (same k q d b t f))

/-- Isolated vertices outside the represented subgraph do not affect
the minor bound when t is positive. -/
theorem Represents.had (h : Represents G J D P) (s : ∀ x y, J.Adj x y → x ∈ D)
    (minor : HadAtMost G t) (tp : 0 < t) : HadAtMost J t := by
  intro n M
  by_cases l : n ≤ 1
  · exact l.trans tp
  have two : 2 ≤ n := by omega
  have link {i j : Fin n} (e : i ≠ j) :
      ∃ x ∈ expand D P (M.branch i), ∃ y ∈ expand D P (M.branch j), G.Adj x y := by
    obtain ⟨v,m,w,k,a⟩ := M.touch e
    obtain ⟨x,b,y,c,g⟩ := h.2 _ (s _ _ a) _ (s _ _ a.symm) a
    exact ⟨x,⟨v,m,s _ _ a,b⟩,y,⟨w,k,s _ _ a.symm,c⟩,g⟩
  refine minor n ⟨fun i => expand D P (M.branch i),?_,?_,fun _ _ e => link e⟩
  · intro i
    obtain ⟨j,e⟩ : ∃ j : Fin n, i ≠ j := by
      by_cases a : i.val = 0
      · exact ⟨⟨1,two⟩,fun k => by have := congrArg Fin.val k; simp [a] at this⟩
      exact ⟨⟨0,by omega⟩,fun k => a (congrArg Fin.val k)⟩
    obtain ⟨x,m,_⟩ := link e
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨x,m⟩,?_⟩
    intro y
    obtain ⟨v,b,k,z⟩ := m
    obtain ⟨w,a,_,c⟩ := y.property
    exact h.path s ((M.connected i).preconnected ⟨_,b⟩ ⟨_,a⟩) _ y k z c
  intro i j e
  apply Set.disjoint_left.mpr
  rintro v ⟨x,a,b,m⟩ ⟨y,c,d,n⟩
  have ne : x ≠ y := by rintro rfl; exact Set.disjoint_left.mp (M.disjoint e) a c
  exact Set.disjoint_left.mp (h.1.separate x b y d ne) m n

end
end AHC.Levels
