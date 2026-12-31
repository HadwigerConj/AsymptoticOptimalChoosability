import AsymptoticHadwiger.ActualGrowth
import AsymptoticHadwiger.EndReplacement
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


def restricted (L : ℕ → ℕ → Prop) (J : Set ℕ) (j : J) := L j.val

/-- Representatives of the patterns on up to k vertices of C. -/
structure Patterns (d : Data) (L : ℕ → ℕ → Prop) (C : Names) (J : Set ℕ) (k : ℕ) : Prop where
  active : J ⊆ ↑d.A
  labels : ∀ i, ∀ x ∈ C, L i x → i ∈ d.A
  copy : ∀ S ⊆ C, S.card ≤ k → ∀ i ∈ d.A,
    ∃ j : J, ∀ x ∈ S, restricted L J j x ↔ L i x

theorem Patterns.minimum (h : Patterns d L C J' k)
    (mn : MinimumFor d.G L (↑d.A) P x) (sub : insert x P ⊆ C)
    (size : P.card + 1 ≤ k) :
    MinimumFor d.G (restricted L J') Set.univ P x := by
  refine ⟨fun i _ => mn.1 i.val (h.active i.property),?_⟩
  intro T t j meet
  apply mn.2 T t j
  intro i m
  obtain ⟨a,q⟩ := h.copy T (t.trans sub)
    ((card_le_card t).trans ((card_insert_le _ _).trans size)) i m
  obtain ⟨u,n,l⟩ := meet a (Set.mem_univ _)
  exact ⟨u,n,(q u n).mp l⟩

theorem Patterns.private_copy (h : Patterns d L C J' k)
    (s : P ⊆ C) (m : x ∈ P) (size : P.card ≤ k)
    (mark : Marked L P x) : Marked (restricted L J') P x := by
  obtain ⟨i,l,o⟩ := mark
  obtain ⟨j,e⟩ := h.copy P s size i (h.labels i x (s m) l)
  exact ⟨j,(e x m).mpr l,fun y t a => o y t ((e y t).mp a)⟩

theorem Patterns.small_growth (h : Patterns d L C J' k)
    (s : S ⊆ C) (size : S.card ≤ k) (g : Growth d.G S w (restricted L J') r) :
    Growth d.G S w L r := by
  refine ⟨g.factor,g.positive,?_⟩
  rintro T sub j i ⟨u,m,p⟩ I t ind miss
  obtain ⟨a,e⟩ := h.copy S s size i (h.labels i u (s (sub m)) p)
  exact g.grow T sub j a ⟨u,m,(e _ (sub m)).mpr p⟩ I t ind
    (fun v l b => miss v l ((e _ (sub (t l))).mp b))

theorem Patterns.cover (h : Patterns d L C J' k) (s : S ⊆ C) (m : x ∈ C)
    (size : 2 ≤ k) (cover : ∀ j, (∃ u ∈ S, restricted L J' j u) → restricted L J' j x)
    (seen : ∃ u ∈ S, L i u) : L i x := by
  obtain ⟨u,t,b⟩ := seen
  have ub : ({x,u} : Names).card ≤ 2 := (card_insert_le x {u}).trans (by simp)
  obtain ⟨j,e⟩ := h.copy {x,u} (insert_subset m (singleton_subset_iff.mpr (s t)))
    (ub.trans size) i (h.labels i u (s t) b)
  exact (e x (mem_insert_self _ _)).mp (cover j ⟨u,t,(e u (by simp)).mpr b⟩)

/-- Growth for representatives on a sample of arbitrary size. -/
theorem TestBounds.representatives (h : TestBounds p y z) (v : Extremal p F U d)
    (room : Room p) (s : Sampled d p.q y S) (hr : 2 < p.L)
    (labels : J' ⊆ ↑d.A) (safe : ∀ i ∈ J', ∀ x ∈ S, x ∉ exceptional d p.q y i)
    (agree : ∀ i ∈ J', ∀ x ∈ S, L i x ↔ d.G.Adj x i) :
    Growth d.G S (rounded p d) (restricted L J') (p.L-1) := by
  have g := h.actual v room s hr J' labels safe
  refine ⟨g.factor,g.positive,?_⟩
  rintro T sub j i ⟨u,m,p⟩ I t ind miss
  exact g.grow T sub j i ⟨u,m,(agree _ i.property _ (sub m)).mp p⟩ I t ind
    (fun x l a => miss _ l ((agree _ i.property _ (sub (t l))).mpr a))
end
end AHC.State.Sample
