import AsymptoticHadwiger.WindowAssignment
import AsymptoticHadwiger.WindowRoots

namespace AHC.Schedule
open Finset Levels Local Filter Real
noncomputable section
open scoped Classical
variable (u : Schedule) (i : Fin u.L) {V : Type} [Fintype V] [DecidableEq V]
  {G F J : SimpleGraph V} {l : V → ℕ} {D t q d : ℕ} {x v : V} {X Y S H : Finset V}
  {K : ℝ}

open Cells

/-- The graph of edges with short level difference. -/
def nearby (G : SimpleGraph V) (l : V → ℕ) (D : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ l x ≤ l y+D ∧ l y ≤ l x+D
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

def inside (l : V → ℕ) (q : ℕ) (v : V) := l v ≤ q ∧ q < l v + u.B i

/-- Keep the vertices outside the window as isolated vertices. -/
def ambient (G : SimpleGraph V) (l : V → ℕ) (q : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ u.inside i l q x ∧ u.inside i l q y
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem ambient_sub : u.ambient i G l q ≤ G := fun _ _ h => h.1

omit [Fintype V] [DecidableEq V] in
theorem ambient_near (g : u.maxB ≤ D) : u.ambient i G l q ≤ nearby G l D := by
  rintro x y ⟨e,⟨a,b⟩,c,d⟩
  have := (u.B_max i).trans g
  exact ⟨e,by omega,by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem weaker (e : F ≤ G) (minor : HadAtMost G t) : HadAtMost F t :=
  minor.of_model ⟨fun x => {x},fun _ => SimpleGraph.Connected.of_subsingleton,
    fun _ _ n => Set.disjoint_singleton.mpr n,
    fun x y a => ⟨x,rfl,y,rfl,e a⟩⟩

omit [DecidableEq V] in
theorem nearby_degree (level : Levelled (u.scales D) G l t) :
    Bounded (nearby G l D) univ ((u.scales D).longDegree t) := by
  intro x _
  have width : (u.scales D).D = D := rfl
  apply le_trans _ (level.long (l x-D) x (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y m
  obtain ⟨_,a,b,c⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,a⟩

omit [DecidableEq V] in
theorem ambient_degree (level : Levelled (u.scales D) G l t) (q : ℕ) :
    Bounded (u.ambient i G l q) univ ((t:ℝ)^(1+u.β i)) := by
  intro x _
  by_cases a : u.inside i l q x
  · have sub (z : V) (m : u.inside i l q z) : z ∈ band l (q+1-u.B i) ((u.scales D).w i) := by
      unfold inside at m
      change z ∈ band l (q+1-u.B i) (4*u.B i+4)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    apply le_trans _ (level.short i _ x (sub x a))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y m
    obtain ⟨_,e,_,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨sub y b,e⟩
  have empty : degreeIn (u.ambient i G l q) univ x = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun _ m => a (mem_filter.mp m).2.2.1
  rw [empty,Nat.cast_zero]
  positivity

omit [DecidableEq V] in
theorem ambient_ball (a : u.inside i l q x) (m : v ∈ ball (u.ambient i G l q) d x) :
    u.inside i l q v := by
  obtain ⟨n,_,p⟩ := (mem_ball.mp m).steps (U := Set.univ) (fun _ _ => Set.mem_univ _)
  cases p.reverse (Set.mem_univ _)
  · exact a
  · rename_i e _
    exact e.2.1

end
end AHC.Schedule
