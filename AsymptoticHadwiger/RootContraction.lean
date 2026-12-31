import AsymptoticHadwiger.RootStep
namespace AHC.RootedBound
open Finset Path State
noncomputable section
variable {G H : SimpleGraph ℕ} {U O A S T Y : Names} {w : ℕ → ℝ}
  {t a i x : ℕ} {L : ℝ}

/-- Only the finite part U of a graph on vertex names is used. -/
def Limited (G : SimpleGraph ℕ) (U : Names) (t : ℕ) : Prop :=
  ∀ H D, Named G U H D → H.IsClique ↑D → D.card ≤ t

theorem Limited.minor (h : Limited G U t) (b : Named G U H S) : Limited H S t :=
  fun K D c => h K D (b.comp c)

def restrictModel (G : SimpleGraph ℕ) (sub : S ⊆ U) : Named G U G S where
  b i := {i}
  sub _ m := singleton_subset_iff.mpr (sub m)
  name _ _ := mem_singleton_self _
  connected i _ := .single i
  separate _ _ _ _ n := by simpa using n
  edges i _ j _ e := ⟨i,mem_singleton_self _,j,mem_singleton_self _,e⟩

theorem Limited.mono (h : Limited G U t) (sub : S ⊆ U) : Limited G S t :=
  h.minor (restrictModel G sub)

theorem Limited.clique (h : Limited G U t) (sub : A ⊆ U) (cl : G.IsClique ↑A) :
    A.card ≤ t := h _ _ (restrictModel G sub) cl

local notation "G₁" => shrink G a (insert a T)
local notation "O₁" => O \ T
local notation "A₁" => insert a A

theorem Step.disj (s : Step G O A w L T Y a) (d : Disjoint O A) : Disjoint O₁ A₁ := by
  apply disjoint_left.mpr
  intro v hv l
  obtain ⟨o,n⟩ := mem_sdiff.mp hv
  have out := disjoint_left.mp d o
  have e := (mem_insert.mp l).resolve_right out
  subst v
  exact n (s.inside (s.root.resolve_right out))

theorem Step.limited (s : Step G O A w L T Y a) (d : Disjoint O A)
    (h : Limited G (O ∪ A) t) : Limited G₁ (O₁ ∪ A₁) t := by
  have root : a ∈ O ∪ A :=
    s.root.elim (fun y => mem_union_left _ (s.sub (s.inside y))) (mem_union_right _)
  apply h.minor (shrink_minor (mem_insert_self a T)
    (insert_subset root (s.sub.trans subset_union_left)) s.joined _)
  intro v hv n
  rcases mem_union.mp hv with o|l
  · obtain ⟨m,out⟩ := mem_sdiff.mp o
    exact ⟨mem_union_left _ m,fun i => out ((mem_insert.mp i).resolve_left n)⟩
  have mem := (mem_insert.mp l).resolve_left n
  exact ⟨mem_union_right _ mem,fun i =>
    disjoint_left.mp d (s.sub ((mem_insert.mp i).resolve_left n)) mem⟩

theorem Step.clique (s : Step G O A w L T Y a) (cl : G.IsClique ↑A) :
    (G₁).IsClique ↑(A₁) := by
  have hit (i) (hi : i ∈ A) (n : a ≠ i) : (G₁).Adj a i := by
    obtain ⟨x,hx,e⟩ := s.touch _ hi n
    exact shrink_label (mem_insert_self _ _) hx n e
  intro i hi j hj ne
  rcases mem_insert.mp hi with e|li
  · subst i
    exact hit _ ((mem_insert.mp hj).resolve_left ne.symm) ne
  rcases mem_insert.mp hj with e|lj
  · subst j
    exact (hit _ li ne.symm).symm
  exact shrink_edge (mem_insert_self _ _) (cl li lj ne)

theorem Step.away_bound (s : Step G O A w L T Y a) (d : Disjoint O A) :
    alpha G₁ w (Path.away G₁ a O₁) + (∑ v ∈ Y, w v) ≤
      if a ∈ A then alpha G w (Path.away G a O) else alpha G w O := by
  obtain ⟨I,sub,ind,eq⟩ := opt G₁ w (Path.away G₁ a O₁)
  have ins (v) (hv : v ∈ I) := (mem_away.mp (sub hv)).1
  have sep : Disjoint I Y := disjoint_left.mpr fun v h k =>
    (mem_sdiff.mp (ins _ h)).2 (s.inside k)
  have anti (v) (hv : v ∈ I) (z) (hz : z ∈ insert a T) : ¬G.Adj z v :=
    fun e => (mem_away.mp (sub hv)).2 (shrink_label (mem_insert_self _ _) hz
      (fun n => disjoint_left.mp (s.disj d) (ins _ hv) (mem_insert.mpr (Or.inl n.symm))) e)
  have independent : G.IsIndepSet ↑(I ∪ Y) := by
    intro x hx y hy ne e
    rcases mem_union.mp hx with m|m <;> rcases mem_union.mp hy with n|n
    · exact ind m n ne (shrink_edge (mem_insert_self _ _) e)
    · exact anti _ m _ (mem_insert_of_mem (s.inside n)) e.symm
    · exact anti _ n _ (mem_insert_of_mem (s.inside m)) e
    · exact s.ind m n ne e
  have inside : I ∪ Y ⊆ O := union_subset
    (fun _ h => (mem_sdiff.mp (ins _ h)).1) (s.inside.trans s.sub)
  rw [← eq,← sum_union sep]
  split
  next ha =>
    apply alpha_ge (away_sub inside _) independent
    intro v hv
    exact (mem_union.mp hv).elim (fun m => anti _ m _ (mem_insert_self _ _)) (s.miss ha v)
  next => exact alpha_ge inside independent

end
end AHC.RootedBound
