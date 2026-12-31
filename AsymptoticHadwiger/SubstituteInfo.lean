import AsymptoticHadwiger.OffReturn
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


def FullAfter (d : Data) (S : Names) (x : ℕ) := ∀ k ∈ d.A, ∃ l ∈ insert x S, d.G.Adj l k

structure SubstituteInfo (p : Params) (d : Data) (L : ℕ → ℕ → Prop)
    (P S I₀ I₁ I₂ : Names) (a i j u x : ℕ) (m₀ g : ℝ) : Prop where
  all : ∀ l, PrivateAt L P a l → L l x
  heavy : g < rounded p d x
  full : FullAfter d S x
  drop : FullAfter d (S.erase u) x
  del : d.G.Adj x j → FullAfter d (S.erase j) x
  first : ∀ k ∈ I₀.erase a, ¬d.G.Adj k x
  second : ¬d.G.Adj x j → ∀ k ∈ I₁.erase a, ¬d.G.Adj k x
  last : rounded p d x < (p.L-1)*m₀ → rounded p d x < (p.L-1)*rounded p d a →
    (∀ k ∈ I₂, ¬d.G.Adj k x) ∧ ¬L i x

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s

theorem info (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (applyRoute : ∀ l, RouteData p d y L C P W J' f n j v i l →
      ∃ b, PrivateAt L P (f n) b ∧ ¬L b j ∧ ∀ t ∈ W, ¬L b t)
    (member : Substitute p d y L C S (f 0) v) :
    SubstituteInfo p d L P S I₀ I₁ I₂ (f 0) i j u v m₀ g := by
  obtain ⟨extra,edge,see⟩ := member
  obtain ⟨l,lab,priv,no⟩ := s.missed test vld room
  have seen := see l lab
  obtain ⟨rest,even⟩ := s.off_path test vld room extra edge priv seen
  have off := s.off_return applyRoute extra edge priv seen no
  have ad := s.path.line.inside 0 (Nat.zero_le _)
  have a := s.ps ad
  have gx := s.extra_growth test vld room extra
  have sub := subset_insert v S
  have gp := gx.restrict (insert_subset_insert v s.ps)
  have out : v ∉ P := fun m => extra.out (s.ps m)
  have full := extra.full s.setup.rules s.path s.ps Subset.rfl see
  have large := extra.single_bound test vld room Subset.rfl s.conn ⟨_,a,edge⟩ full
    (s.first.trans (erase_subset _ _)) s.ind0
  have all (k) (h : PrivateAt L P (f 0) k) : L k v := by
    by_contra miss
    have b := s.path.missed_at_start gp edge out even h miss
    rw [s.evenGain] at b
    exact s.gains.covers large b
  have drop := extra.full s.setup.rules s.path s.pu (erase_subset _ _)
    (fun k m => all k (s.label m))
  have ne : f n ≠ f 0 := fun eq => (Nat.ne_of_gt s.path.len)
    (s.path.line.inj n le_rfl 0 (Nat.zero_le _) eq)
  have del (touch : d.G.Adj v j) : FullAfter d (S.erase j) v := by
    apply extra.delete_full s.setup.rules s.path s.inside s.pj see
    intro k b
    by_contra miss
    exact gx.different_profiles (sub s.js) (mem_insert_self _ _) b miss seen
      (fun m => ne (priv.2 _ (s.path.line.inside n le_rfl) (s.inc l m))) touch.symm
  have heavy : g < rounded p d v := by
    by_cases touch : d.G.Adj v j
    · have b := extra.single_bound test vld room (erase_subset _ _) s.del
        ⟨_,s.pj ad,edge⟩ (del touch) s.first s.ind0
      have h := s.gains.large
      unfold excess at b h
      linarith only [b,h,s.gains.max_lt,add_sum_erase S (rounded p d) s.js]
    rw [s.maximum]
    exact max_lt large (extra.single_bound test vld room (erase_subset _ _) s.drop
      ⟨_,s.pu ad,edge⟩ drop s.second s.ind1)
  have clean (k) (e : k ≠ f 0) (m : k ∈ parity f n 0 ∪ W) : ¬d.G.Adj k v :=
    (mem_union.mp m).elim (fun t => even _ (mem_erase.mpr ⟨e,t⟩)) (off _)
  refine ⟨all,heavy,full,drop,del,?_,?_,?_⟩
  · intro k h
    exact clean _ (mem_erase.mp h).1 (s.even0 (mem_erase.mp h).2)
  · intro miss k h e
    exact clean _ (mem_erase.mp h).1 ((mem_insert.mp (s.even1 (mem_erase.mp h).2)).resolve_left
      (fun eq => miss (eq ▸ e.symm))) e
  intro small low
  constructor
  · intro k b e
    rcases mem_union.mp (s.odd2 b) with t|m
    · have diff : k ≠ f 0 := fun eq => s.path.odd_inside.2 (eq ▸ t)
      have m := mem_erase.mpr ⟨diff,(mem_erase.mp (s.path.odd_inside.1 t)).2⟩
      have eq : k = f 1 := by_contra fun h => rest k (mem_erase.mpr ⟨h,m⟩) e
      have b := s.path.touches_odd gp out priv seen (eq ▸ e)
      rw [s.oddGain] at b
      exact small.not_ge b.le
    exact off _ m e
  intro h
  have b := gp.heavier (mem_insert_of_mem ad) (mem_insert_self _ _) edge
    (fun t => ne (s.priv.2 _ ad t).symm) h
  exact low.not_ge b.le
end Designations
end
end AHC.State.Sample
