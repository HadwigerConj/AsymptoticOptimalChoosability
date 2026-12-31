import AsymptoticHadwiger.HeavyBranches
import AsymptoticHadwiger.MinorDegrees

namespace AHC.Levels
open Finset Real
noncomputable section
open scoped Classical
variable {V ι : Type} {A B U X : Finset V} {G : SimpleGraph V}
  {k t m n s : ℕ} {P Q : V → Set V} {x y z : V}
variable [DecidableEq V] {F D L W S Y : Finset V} {T : V → Finset V}
  {d e : ℝ} {a b : V}

def front (G : SimpleGraph V) (S U : Finset V) :=
  U.filter fun x => ∃ y ∈ S, G.Adj y x

omit [DecidableEq V] in
theorem front_mono (h : U ⊆ W) (G : SimpleGraph V) (S : Finset V) :
    front G S U ⊆ front G S W :=
  filter_subset_filter _ h

/-- T a is a connected set promoted at this index. The index a
is a vertex of the set. Sets that later meet U are retained for
counting, with their contractions omitted. -/
structure Pack (G : SimpleGraph V) (L F : Finset V) (T : V → Finset V) (d : ℝ) : Prop where
  mark : ∀ a ∈ F, a ∈ T a
  sub : ∀ a ∈ F, T a ⊆ L
  connected : ∀ a ∈ F, (G.induce (T a : Set V)).Connected
  small : ∀ a ∈ F, ((T a).card:ℝ) ≤ d
  disjoint : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (T a) (T b)

namespace Pack

omit [DecidableEq V] in
theorem empty (G : SimpleGraph V) (L : Finset V) (T : V → Finset V) (d : ℝ) :
    Pack G L ∅ T d := by constructor <;> simp

omit [DecidableEq V] in
theorem mono (h : Pack G L F T d) (inc : L ⊆ W) :
    Pack G W F T d :=
  { h with sub := fun a m => (h.sub a m).trans inc }

omit [DecidableEq V] in
theorem fresh (h : Pack G L F T d) (out : Disjoint S L) (m : a ∈ S) : a ∉ F :=
  fun e => disjoint_left.mp out m (h.sub a e (h.mark a e))

theorem add (h : Pack G L F T d) (out : Disjoint S L) (m : a ∈ S)
    (connected : (G.induce (S : Set V)).Connected) (small : (S.card:ℝ) ≤ d) :
    Pack G (L ∪ S) (insert a F) (Function.update T a S) d := by
  have eq (x : V) (e : x ∈ F) : Function.update T a S x = T x :=
    Function.update_of_ne (fun (z : x = a) => h.fresh out m (z ▸ e)) _ _
  have sep (x : V) (e : x ∈ F) : Disjoint S (T x) := out.mono_right (h.sub x e)
  constructor
  · intro x e
    rcases mem_insert.mp e with rfl|u
    · simpa using m
    rw [eq _ u]
    exact h.mark _ u
  · intro x e
    rcases mem_insert.mp e with rfl|u
    · rw [Function.update_self]; exact subset_union_right
    rw [eq _ u]
    exact (h.sub _ u).trans subset_union_left
  · intro x e
    rcases mem_insert.mp e with rfl|u
    · rw [Function.update_self]; exact connected
    rw [eq _ u]
    exact h.connected _ u
  · intro x e
    rcases mem_insert.mp e with rfl|u
    · simpa using small
    rw [eq _ u]
    exact h.small _ u
  intro x e y f ne
  rcases mem_insert.mp e with rfl|u <;> rcases mem_insert.mp f with z|v
  · exact (ne z.symm).elim
  · rw [Function.update_self,eq _ v]
    exact sep _ v
  · rw [z,Function.update_self,eq _ u]
    exact (sep _ u).symm
  rw [eq _ u,eq _ v]
  exact h.disjoint _ u _ v ne

theorem count (h : Pack G L F T d) (sub : S ⊆ F.biUnion T) :
    (S.card:ℝ) ≤ F.card * d := by
  have bound := (card_le_card sub).trans card_biUnion_le
  have z := Nat.cast_le (α:=ℝ) |>.mpr bound
  rw [Nat.cast_sum] at z
  apply z.trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h.small
end Pack
end
end AHC.Levels
