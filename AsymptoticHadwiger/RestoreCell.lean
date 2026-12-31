import AsymptoticHadwiger.MinorSupport
import AsymptoticHadwiger.RetainedMinor

namespace AHC.Levels
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G J : SimpleGraph V} {P : V → Set V}
  {X D L S U : Finset V} {t n k : ℕ} {r ξ : ℝ} {x y : V}

namespace Retained
variable (R : Retained G J L U)

/-- Keep the higher minor and restore the original graph on X,
including the original edges from X to the retained vertices. -/
def restore (R : Retained G J L U) (X : Finset V) : SimpleGraph V where
  Adj x y := J.Adj x y ∨ (x ∈ X ∨ y ∈ X) ∧ (x ∈ X ∨ x ∈ R.D) ∧
    (y ∈ X ∨ y ∈ R.D) ∧ G.Adj x y
  symm := ⟨by
    rintro x y (e|⟨a,b,c,e⟩)
    · exact .inl e.symm
    exact .inr ⟨a.symm,c,b,e.symm⟩⟩
  loopless := ⟨by
    rintro x (e|⟨_,_,_,e⟩) <;> exact e.ne rfl⟩

theorem outside (off : Disjoint X L) (m : x ∈ X) : x ∉ R.D :=
  fun n => disjoint_left.mp off m (R.contained x n (R.root x n))

theorem within (off : Disjoint X L) (m : x ∈ X) (n : y ∈ X) :
    (R.restore X).Adj x y ↔ G.Adj x y :=
  ⟨fun e => e.elim (fun a => (R.outside off m (R.support _ _ a)).elim) (fun w => w.2.2.2),
    fun a => .inr ⟨.inl m,.inl m,.inl n,a⟩⟩

theorem contact (off : Disjoint X L) (m : x ∈ X) (n : y ∈ U) :
    (R.restore X).Adj x y ↔ G.Adj x y :=
  ⟨fun e => e.elim (fun a => (R.outside off m (R.support _ _ a)).elim) (fun w => w.2.2.2),
    fun a => .inr ⟨.inl m,.inl m,.inr (R.keep n),a⟩⟩

def lifted (x : V) := if x ∈ R.D then R.P x else ({x} : Set V)

theorem restored_model [DecidableEq V] (off : Disjoint X L) :
    Represents G (R.restore X) (X ∪ R.D) R.lifted := by
  have mark (x : V) (_ : x ∈ X ∪ R.D) : x ∈ R.lifted x := by
    unfold lifted
    split
    · exact R.root _ (by assumption)
    exact Set.mem_singleton _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x _
    by_cases a : x ∈ R.D
    · rw [lifted,if_pos a]
      exact R.model.1.connected _ a
    rw [lifted,if_neg a]
    exact SimpleGraph.Connected.of_subsingleton
  · intro x m y n w
    rcases mem_union.mp m with a|a <;> rcases mem_union.mp n with b|b
    · rw [lifted,lifted,if_neg (R.outside off a),if_neg (R.outside off b)]
      exact Set.disjoint_singleton.mpr w
    · rw [lifted,lifted,if_neg (R.outside off a),if_pos b]
      exact Set.disjoint_singleton_left.mpr fun c => disjoint_left.mp off a (R.contained _ b c)
    · rw [lifted,lifted,if_pos a,if_neg (R.outside off b)]
      exact Set.disjoint_singleton_right.mpr fun c => disjoint_left.mp off b (R.contained _ a c)
    rw [lifted,lifted,if_pos a,if_pos b]
    exact R.model.1.separate x a y b w
  intro x m y n e
  rcases e with a|⟨_,_,_,g⟩
  · have b := R.support _ _ a
    have c := R.support _ _ a.symm
    exact (R.model.2 x b y c a).enlarge (by rw [lifted,if_pos b]) (by rw [lifted,if_pos c])
  exact ⟨x,mark _ m,y,mark _ n,g⟩

theorem restored_had (off : Disjoint X L) (minor : HadAtMost G t) (tp : 0 < t) :
    HadAtMost (R.restore X) t := by
  apply (R.restored_model off).had _ minor tp
  rintro x y (e|⟨_,m,_⟩)
  · exact mem_union_right _ (R.support _ _ e)
  exact mem_union.mpr m

end Retained
end
end AHC.Levels
