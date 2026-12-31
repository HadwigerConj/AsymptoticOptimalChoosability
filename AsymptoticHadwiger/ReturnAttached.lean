import AsymptoticHadwiger.Across
import AsymptoticHadwiger.PrefixSides
import AsymptoticHadwiger.ReturnSet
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

variable {N K M' : Names} {o : ℝ}

variable {H₀ l₀ m₀ ω : ℝ} {I₀ I₁ I₂ : Names}

variable {c' : ℕ → Bool} {l : ℕ} {R₀ : Names}

def ReturnSet.even (R : Names) (c : ℕ → Bool) (x : ℕ) :=
  R.filter fun t => c t = c x

theorem ReturnSet.ind (ret : ReturnSet p d L W x R₀ c') :
    d.G.IsIndepSet ↑(ReturnSet.even R₀ c' x) :=
  ret.bip.side (fun k => k = c' x) (fun _ _ a b => a.trans b.symm)

theorem join_neighbours (a : ℕ) (m : ∀ t ∈ T, d.G.Adj a t) :
    Joined d.G (insert a T) := by
  induction T using Finset.induction_on with
  | empty => exact .single _
  | insert t T _ ih =>
    rw [insert_comm]
    exact (ih (fun u b => m u (mem_insert_of_mem b))).add (mem_insert_self _ _)
      (m _ (mem_insert_self _ _))

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


theorem return_disjoint (extra : Additional p d y C S x) (ret : ReturnSet p d L W x R₀ c') :
    Disjoint (insert j P) R₀ := by
  have sub := insert_subset s.js s.ps
  exact (disjoint_insert_right.mpr ⟨fun m => extra.out (sub m),s.dis⟩).mono_right ret.sub

theorem return_off (ret : ReturnSet p d L W x R₀ c')
    (off : ∀ t ∈ P, ¬d.G.Adj t x) (u) (m : u ∈ P) (t) (h : t ∈ R₀)
    (e : d.G.Adj u t) : u = f n ∧ t ∈ W := by
  have b := (mem_insert.mp (ret.sub h)).resolve_left fun a => off _ m (a ▸ e)
  exact ⟨by_contra fun a =>
    s.off _ (mem_insert_of_mem (mem_erase.mpr ⟨a,m⟩)) _ b e,b⟩

theorem return_attached
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p) (hs : δ ≤ 1/100)
    (extra : Additional p d y C S x) (ret : ReturnSet p d L W x R₀ c')
    (off : ∀ t ∈ P, ¬d.G.Adj t x)
    (full : ∀ k ∈ d.A, ∃ t ∈ P ∪ R₀, d.G.Adj t k) : ∀ t ∈ R₀, ¬d.G.Adj (f n) t := by
  intro t m e
  let E := ReturnSet.even R₀ c' x
  let N := E.filter (fun v => d.G.Adj (f n) v)
  have er : E ⊆ R₀ := filter_subset _ _
  have ne : N ⊆ E := filter_subset _ _
  have adj (v) (h : v ∈ N) := (mem_filter.mp h).2
  have side := parity_sides s.path.line s.path.eq
  have ep : parity f n 0 ⊆ P := side.cover ▸ subset_union_left
  have b := s.path.line.inside n le_rfl
  have nw : N ⊆ W := fun _ h => (s.return_off ret off _ b _ (er (ne h)) (adj _ h)).2
  have gr := s.extra_growth test vld room extra
  have gs := gr.restrict (subset_insert x S)
  have cost := s.prefix_cost gs nw (join_neighbours _ adj) Subset.rfl (ret.ind.mono ne)
  have sub : P ∪ R₀ ⊆ insert x S :=
    union_subset (s.ps.trans (subset_insert _ _)) (ret.sub.trans (insert_subset_insert _ s.ws))
  have ind : d.G.IsIndepSet ↑(parity f n 0 ∪ (E \ N)) := by
    refine independent_across side.even (ret.ind.mono (show (↑(E \ N) : Set ℕ) ⊆ ↑E
      from sdiff_subset)) ?_
    intro u l v n' a
    obtain ⟨h,r⟩ := mem_sdiff.mp n'
    have eq := (s.return_off ret off u (ep l) v (er h) a).1
    exact r (mem_filter.mpr ⟨h,eq ▸ a⟩)
  have dsub : E \ N ⊆ R₀ := sdiff_subset.trans er
  have h := test.full vld room (extra.sample.mono sub)
    (side.joined.union_edge ret.connected b m e) full (union_subset_union ep dsub) ind
  have dis := (s.return_disjoint extra ret).mono_left (subset_insert _ _)
  rw [sum_union (dis.mono ep dsub),sum_union dis] at h
  have upper := (s.margins gs hs).2
  have weight : rounded p d x ≤ halfExcess p d R₀ E := ret.weight
  unfold halfExcess at cost weight
  unfold endMargin at cost upper
  linarith only [h,cost,upper,weight,sum_sdiff ne (f:=rounded p d),gr.positive _ (mem_insert_self _ _)]

theorem return_not_full
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p) (hs : δ ≤ 1/100)
    (extra : Additional p d y C S x) (ret : ReturnSet p d L W x R₀ c')
    (off : ∀ t ∈ P, ¬d.G.Adj t x)
    (ev : Additional p d y C S v) (av : d.G.Adj (f 0) v) (ne : v ≠ x)
    (small : rounded p d v ≤ rounded p d (f 0))
    (link : Connection p d y S T v x (2 * δ * rounded p d (f n) / 3))
    (full : ∀ k ∈ d.A, ∃ t ∈ P ∪ R₀, d.G.Adj t k) : False := by
  have rest := s.return_attached test vld room hs extra ret off full
  have gr := s.extra_growth test vld room extra
  have gs := gr.restrict (subset_insert x S)
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have b := s.path.line.inside n le_rfl
  have side := parity_sides s.path.line s.path.eq
  have ep : parity f n 0 ⊆ P := side.cover ▸ subset_union_left
  let E := ReturnSet.even R₀ c' x
  have er : E ⊆ R₀ := filter_subset _ _
  have ind : d.G.IsIndepSet ↑(parity f n 0 ∪ E) := by
    refine independent_across side.even ret.ind ?_
    intro u h t m e
    exact rest _ (er m) ((s.return_off ret off u (ep h) t (er m) e).1 ▸ e)
  have con := side.joined.add a av
  have ins : insert v P ∪ R₀ ⊆ insert v (insert x S) :=
    union_subset (insert_subset_insert v (s.ps.trans (subset_insert _ _)))
      ((ret.sub.trans (insert_subset_insert _ s.ws)).trans (subset_insert _ _))
  have all (k) (m : k ∈ d.A) : ∃ t ∈ insert v P ∪ R₀, d.G.Adj t k := by
    obtain ⟨t,h,e⟩ := full k m
    exact ⟨_,union_subset_union (subset_insert _ _) Subset.rfl h,e⟩
  have sub := union_subset_union (ep.trans (subset_insert v _)) er
  have pos := gs.positive _ (s.ps b)
  have hd := s.setup.pos
  have h := link.bound test vld room (by positivity) con ret.connected
    (mem_insert_self _ _) ret.start ins all sub ind
  have dis := (s.return_disjoint extra ret).mono_left (subset_insert _ _)
  have out : v ∉ P := fun m => ev.out (s.ps m)
  have no : v ∉ R₀ := fun m => ev.out (s.ws ((mem_insert.mp (ret.sub m)).resolve_left ne))
  have dv := disjoint_insert_left.mpr ⟨no,dis⟩
  have nonneg := sum_nonneg (f:=rounded p d) (s:=parity f n 0 ∪ E)
    (fun _ m => (p.hb.trans (vld.rounded_lower room (link.sample.sub (mem_union_left _ (ins (sub m)))))).le)
  have le := mul_le_mul_of_nonneg_right p.hl nonneg
  unfold excess at h
  rw [sum_union dv,sum_insert out] at h
  rw [sum_union (dis.mono ep er)] at h le
  have lo := (s.margins gs hs).1
  have weight : rounded p d x ≤ halfExcess p d R₀ E := ret.weight
  unfold halfExcess at weight
  unfold endMargin at lo
  linarith only [lo,weight,gr.positive _ (mem_insert_self _ _),small,h,le]
end Designations
end
end AHC.State.Sample
