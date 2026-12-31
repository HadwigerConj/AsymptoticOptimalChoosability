import AsymptoticHadwiger.ConnectionCases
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

def endMargin (p : Params) (d : Data) (P E : Names) (a : ℕ) :=
  2 * (∑ v ∈ E, rounded p d v) - (∑ v ∈ P, rounded p d v) - rounded p d a

def halfExcess (p : Params) (d : Data) (S I : Names) :=
  2 * (∑ v ∈ I, rounded p d v) - ∑ v ∈ S, rounded p d v

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


/-- The quantity called μ in Section 9, without normalising the last weight. -/
theorem margins (gr : Growth d.G S (rounded p d) L (p.L-1)) (hs : δ ≤ 1/100) :
    2 * δ * rounded p d (f n) / 3 < endMargin p d P (parity f n 0) (f 0) ∧
    endMargin p d P (parity f n 0) (f 0) < rounded p d (f 0) := by
  have path := s.path
  obtain ⟨leaf,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have sides := parity_sides path.line path.eq
  have ep : parity f n 0 ⊆ P := sides.cover ▸ subset_union_left
  have op : parity f n 1 ⊆ P := sides.cover ▸ subset_union_right
  have union := sum_union (f:=rounded p d) sides.disjoint
  rw [sides.cover] at union
  have ea : f 0 ∈ parity f n 0 := in_parity.mpr ⟨0,Nat.zero_le _,rfl,rfl⟩
  have eb : f n ∈ parity f n 0 := in_parity.mpr ⟨n,le_rfl,
    even_length (path.line.number path.growth path.len path.left path.right).toHyp,rfl⟩
  unfold endMargin
  constructor
  · obtain ⟨k,t,only⟩ := path.left
    have h := path.growth.grow _ (erase_subset _ _) (leaf.right.delete leaf.joined) k
      ⟨_,mem_erase.mpr ⟨leaf.diff,leaf.left.1⟩,t⟩ _ path.odd_inside.1 sides.odd
      (fun v m h => path.odd_inside.2 (only _ (op m) h ▸ m))
    rw [s.setup.rate] at h
    have e := add_sum_erase P (rounded p d) leaf.right.1
    have ba := mem_erase.mpr ⟨leaf.diff.symm,eb⟩
    have b := single_le_sum (f:=rounded p d)
      (fun _ m => (path.growth.positive _ (ep (mem_erase.mp m).2)).le) ba
    have hp := path.growth.positive _ leaf.right.1
    have ab := s.heavier_end gr
    have dbl := add_sum_erase (parity f n 0) (rounded p d) ea
    have t : δ * rounded p d (f n) < (1+δ) *
        (2 * (∑ v ∈ parity f n 0, rounded p d v) - (∑ v ∈ P, rounded p d v) -
        rounded p d (f 0)) := by
      linarith only [e,h,ab,union,mul_le_mul_of_nonneg_left b s.setup.pos.le,
        congrArg (δ * ·) dbl,congrArg (δ * ·) union]
    apply lt_of_mul_lt_mul_left _ (by linarith only [s.setup.pos] : 0 ≤ 1+δ)
    have v := mul_pos s.setup.pos hp
    linarith only [t,v,mul_le_mul_of_nonneg_right hs v.le]
  have sub := (erase_subset (f 0) _).trans ep
  have h := path.growth.half Subset.rfl leaf.joined path.left leaf.left.1 sub
    (sides.even.mono (show (↑((parity f n 0).erase (f 0)) : Set ℕ) ⊆ ↑(parity f n 0)
      from erase_subset _ _)) (notMem_erase _ _)
  linarith only [h,add_sum_erase (parity f n 0) (rounded p d) ea]

/-- The same growth test pays for either the neighbours of b or the
odd positions on a prefix of Q. -/
theorem prefix_cost (gr : Growth d.G S (rounded p d) L (p.L-1))
    (tw : T ⊆ W) (con : Joined d.G (insert (f n) T))
    (sub : Y ⊆ T) (ind : d.G.IsIndepSet ↑Y) :
    halfExcess p d T Y < endMargin p d P (parity f n 0) (f 0) := by
  have path := s.path
  obtain ⟨leaf,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have sides := parity_sides path.line path.eq
  have union := sum_union (f:=rounded p d) sides.disjoint
  rw [sides.cover] at union
  have b := mem_erase.mpr ⟨leaf.diff.symm,leaf.right.1⟩
  have joined := (leaf.left.delete leaf.joined).common con b (mem_insert_self _ _)
  rw [union_insert,insert_eq_of_mem (mem_union_left _ b)] at joined
  have op : parity f n 1 ⊆ P.erase (f 0) := by
    intro x m
    exact mem_erase.mpr ⟨fun e => path.odd_inside.2 (e ▸ m),(mem_erase.mp (path.odd_inside.1 m)).2⟩
  have inT := union_subset ((erase_subset (f 0) P).trans s.ps) (tw.trans s.ws)
  have off (x) (m : x ∈ parity f n 1) (u) (h : u ∈ Y) :=
    s.off x (mem_insert_of_mem (path.odd_inside.1 m)) u (tw (sub h))
  have h := gr.grow _ inT joined i ⟨_,mem_union_left _ b,s.priv.1⟩ _
    (union_subset_union op sub) (independent_across sides.odd ind off)
    (fun v m e => (mem_union.mp m).elim (fun a => (mem_erase.mp (path.odd_inside.1 a)).1
      (s.priv.2 v (mem_erase.mp (path.odd_inside.1 a)).2 e)) (fun a => s.miss v (tw (sub a)) e))
  have nonneg := sum_nonneg (f:=rounded p d) (s:=parity f n 1 ∪ Y)
    (fun _ m => (gr.positive _ (inT (union_subset_union op sub m))).le)
  have u := (mul_le_mul_of_nonneg_right (show 2 ≤ 1+(p.L-1) by linarith only [gr.factor])
    nonneg).trans_lt h
  have dis := s.dis.mono ((erase_subset (f 0) P).trans (subset_insert _ _)) tw
  rw [sum_union (dis.mono op sub),sum_union dis] at u
  unfold endMargin halfExcess
  linarith only [u,union,add_sum_erase P (rounded p d) leaf.left.1]
end Designations
end
end AHC.State.Sample
