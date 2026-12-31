import AsymptoticHadwiger.SubstituteGains
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

/-- The common geometric hypotheses in Sections 8 and 9. The paths P
and T meet at b = f n = g 0. Here W = T - b. The partial vertex x need
not be adjacent to the penultimate vertex of P. -/
structure PathPair (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (P T W S : Names) (f g : ℕ → ℕ) (n m x : ℕ) : Prop where
  path : FirstPath d p.q y L P f n (rounded p d) (p.L-1)
  line : Line d.G T g m
  eq : vertices g m = T
  len : 0 < m
  start : g 0 = f n
  beyond : W = T.erase (f n)
  all : S = insert x P ∪ W
  dis : Disjoint (insert x P) W
  out : x ∉ P
  edge : d.G.Adj (f n) x
  avoid : ∀ t ∈ (parity f n 0).erase (f n), ¬d.G.Adj t x
  off : ∀ v ∈ insert x (P.erase (f n)), ∀ t ∈ W, ¬d.G.Adj v t
  hit : ∃ i, PrivateAt L P (f n) i ∧ ∀ t ∈ W, ¬L i t
  miss : ∃ j, PrivateAt L P (f n) j ∧ ¬L j x
  left : ∃ h, PrivateAt L P (f 0) h ∧ ∀ t ∈ W, ¬L h t
  right : Marked L T (g m)
  growth : Growth d.G S (rounded p d) L (p.L-1)

namespace PathPair
variable (a : PathPair p d y L P T W S f g n m x)
include a

theorem bp : f n ∈ P := a.path.line.inside _ le_rfl
theorem bt : f n ∈ T := a.start ▸ a.line.inside _ (Nat.zero_le _)
theorem ap : f 0 ∈ P := a.path.line.inside _ (Nat.zero_le _)
theorem ut : g m ∈ T := a.line.inside _ le_rfl

theorem ab : f 0 ≠ f n :=
  fun e => (Nat.ne_of_gt a.path.len) (a.path.line.inj _ le_rfl _ (Nat.zero_le _) e.symm)

theorem ub : g m ≠ f n := by
  rw [← a.start]
  exact fun e => (Nat.ne_of_gt a.len) (a.line.inj _ le_rfl _ (Nat.zero_le _) e)

theorem uw : g m ∈ W := by rw [a.beyond]; exact mem_erase.mpr ⟨a.ub,a.ut⟩
theorem tw : T = insert (f n) W := by rw [a.beyond,insert_erase a.bt]
theorem ps : P ⊆ S := by rw [a.all]; exact (subset_insert _ _).trans subset_union_left
theorem ws : W ⊆ S := by rw [a.all]; exact subset_union_right
theorem ts : T ⊆ S := by rw [a.tw]; exact insert_subset (a.ps a.bp) a.ws
theorem xs : x ∈ S := by rw [a.all]; exact mem_union_left _ (mem_insert_self _ _)
theorem pw : Disjoint P W := a.dis.mono_left (subset_insert _ _)
theorem xw : x ∉ W := disjoint_left.mp a.dis (mem_insert_self _ _)
theorem up : g m ∉ P := disjoint_right.mp a.pw a.uw
theorem xt : x ∉ T := by
  rw [a.tw]
  exact fun h => (mem_insert.mp h).elim a.edge.ne.symm a.xw

theorem gr : Growth d.G T (rounded p d) L (p.L-1) := a.growth.restrict a.ts
theorem mark : Marked L T (g 0) := by
  obtain ⟨i,h,m⟩ := a.hit
  rw [a.start,a.tw]
  exact ⟨i,h.1,fun _ b l => (mem_insert.mp b).resolve_right fun v => m _ v l⟩

theorem eb : f n ∈ parity f n 0 :=
  in_parity.mpr ⟨n,le_rfl,even_length
    (a.path.line.number a.path.growth a.path.len a.path.left a.path.right).toHyp,rfl⟩
theorem ea : f 0 ∈ parity f n 0 := in_parity.mpr ⟨0,a.path.len.le,rfl,rfl⟩
theorem qb : f n ∈ parity g m 0 := in_parity.mpr ⟨0,Nat.zero_le _,rfl,a.start⟩
theorem qu : g m ∈ parity g m 0 :=
  in_parity.mpr ⟨m,le_rfl,even_length (a.line.number a.gr a.len a.mark a.right).toHyp,rfl⟩

end PathPair
end
end AHC.State.Sample
