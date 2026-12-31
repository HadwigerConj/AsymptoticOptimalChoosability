import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite simple graphs, branch sets and list colouring over arbitrary palettes. -/
namespace AHC
open Finset
variable {V : Type} {G : SimpleGraph V} {k n : ℕ}

/-- A complete minor witnessed by disjoint connected vertex sets. -/
structure Model (G : SimpleGraph V) (n : ℕ) where
  branch : Fin n → Set V
  connected : ∀ i, (G.induce (branch i)).Connected
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (branch i) (branch j)
  touch : ∀ ⦃i j⦄, i ≠ j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y

/-- The predicate had(G) ≤ t, avoiding a convention for the maximum on an empty graph. -/
def HadAtMost (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ n, Model G n → n ≤ t

def Choosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) (L : V → Finset C), (∀ v, k ≤ (L v).card) →
    ∃ f : V → C, (∀ v, f v ∈ L v) ∧ ∀ ⦃v w⦄, G.Adj v w → f v ≠ f w

theorem Choosable.mono (h : Choosable G k) (hk : k ≤ n) : Choosable G n :=
  fun C L hL => h C L fun v => hk.trans (hL v)

theorem Choosable.colorable (h : Choosable G k) : G.Colorable k := by
  obtain ⟨f, _, hf⟩ := h (Fin k) (fun _ => univ) (by simp)
  exact ⟨SimpleGraph.Coloring.mk f (fun a => hf a)⟩

/-- Greedy colouring in reverse order. Every induced subgraph must have a vertex
with fewer than k neighbours inside it. -/
theorem greedy [Fintype V] [DecidableRel G.Adj]
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card < k) :
    Choosable G k := by
  classical
  intro C L hL
  have aux (S : Finset V) : ∃ f : V → Option C,
      (∀ v ∈ S, ∃ c ∈ L v, f v = some c) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f v ≠ f w := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases he : S.Nonempty
      · obtain ⟨v, hv, hvk⟩ := h S he
        obtain ⟨f, hf, hp⟩ := ih (S.erase v) (erase_ssubset hv)
        have lt : ((S.filter (G.Adj v)).image f).card < ((L v).image some).card := by
          rw [card_image_of_injective _ (show Function.Injective (@some C) from fun _ _ => Option.some.inj)]
          exact card_image_le.trans_lt (hvk.trans_le (hL v))
        obtain ⟨_, hc, hn⟩ := exists_mem_notMem_of_card_lt_card lt
        obtain ⟨c, hcv, rfl⟩ := mem_image.mp hc
        have diff (w) (hw : w ∈ S) (ha : G.Adj v w) : some c ≠ f w :=
          fun e => hn (mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, ha⟩, e.symm⟩)
        refine ⟨fun w => if w = v then some c else f w, ?_, ?_⟩
        · intro w hw
          dsimp only; split_ifs with e
          · subst w; exact ⟨c, hcv, rfl⟩
          · exact hf w (mem_erase.mpr ⟨e, hw⟩)
        · intro x hx y hy a
          dsimp only; split_ifs with ex ey ey
          · exact (a.ne (ex.trans ey.symm)).elim
          · subst x; exact diff y hy a
          · subst y; exact (diff x hx a.symm).symm
          · exact hp x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) a
      · exact ⟨fun _ => none, fun v hv => (he ⟨v,hv⟩).elim,
          fun v hv => (he ⟨v,hv⟩).elim⟩
  obtain ⟨f, hf, hp⟩ := aux univ
  choose g hg eq using fun v => hf v (mem_univ v)
  exact ⟨g, hg, fun v w a e => hp v (mem_univ v) w (mem_univ w) a
    (by rw [eq v, eq w, e])⟩

variable [Fintype V]

theorem choosable_card (G : SimpleGraph V) : Choosable G (Fintype.card V) := by
  classical
  apply greedy
  intro S hS
  obtain ⟨v,hv⟩ := hS
  refine ⟨v,hv,lt_of_lt_of_le (card_lt_card ?_) (card_le_univ S)⟩
  exact ⟨filter_subset _ _, fun h => G.irrefl ((mem_filter.mp (h hv)).2)⟩

theorem exists_choosable (G : SimpleGraph V) : ∃ k, Choosable G k :=
  ⟨_, choosable_card G⟩

noncomputable def listChromatic (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_choosable G)

theorem listChromatic_spec (G : SimpleGraph V) : Choosable G (listChromatic G) := by
  classical
  exact Nat.find_spec (exists_choosable G)

theorem listChromatic_le_iff : listChromatic G ≤ k ↔ Choosable G k := by
  classical
  exact ⟨(listChromatic_spec G).mono, fun h => Nat.find_min' (exists_choosable G) h⟩

theorem ordinary_le_list (G : SimpleGraph V) : G.chromaticNumber ≤ listChromatic G :=
  (listChromatic_spec G).colorable.chromaticNumber_le

end AHC
