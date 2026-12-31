import AsymptoticHadwiger.HalfSide
import AsymptoticHadwiger.Margin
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

variable {c' : ℕ → Bool} {l : ℕ}

structure ReturnSet (p : Params) (d : Data) (L : ℕ → ℕ → Prop) (W : Names) (x : ℕ)
    (R : Names) (c : ℕ → Bool) : Prop where
  sub : R ⊆ insert x W
  start : x ∈ R
  connected : Joined d.G R
  delete : Joined d.G (R.erase x) ∨ R = {x}
  bip : Proper d.G R c
  cover : ∀ i, (∃ u ∈ insert x W, L i u) → ∃ u ∈ R, L i u
  weight : rounded p d x ≤ halfExcess p d R (R.filter fun u => c u = c x)

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s



/-- One choice of R suffices in both cases. It retains all labels
met by x and the positive positions of the return path. -/
theorem return_set (gr : Growth d.G (insert x S) (rounded p d) L (p.L-1))
    (touch : ∃ t ∈ W, d.G.Adj t x)
    (seen : L l x) (miss : ∀ t ∈ W, ¬L l t) :
    ∃ R c, ReturnSet p d L W x R c := by
  classical
  let A := insert x W
  let B : Set ℕ := {i | ∃ u ∈ A, L i u}
  let candidates := A.powerset.filter fun R => Joined d.G R ∧ Path.Meets L B R
  obtain ⟨t,m,e⟩ := touch
  have ok : A ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl,s.con.add m e,fun _ h => h⟩
  obtain ⟨R,r,small⟩ := exists_min_image candidates Finset.card ⟨A,ok⟩
  obtain ⟨u,j,all⟩ := mem_filter.mp r
  have a := mem_powerset.mp u
  have mn (T) (h : T ⊂ R) (con : Joined d.G T) (mt : Path.Meets L B T) : False :=
    (card_lt_card h).not_ge (small _ (mem_filter.mpr ⟨mem_powerset.mpr (h.1.trans a),con,mt⟩))
  have only (v) (h : v ∈ R) (t : L l v) : v = x :=
    (mem_insert.mp (a h)).resolve_right fun n => miss v n t
  obtain ⟨v,b,dv⟩ := all l ⟨_,mem_insert_self _ _,seen⟩
  have xr : x ∈ R := only v b dv ▸ b
  have mx : Marked L R x := ⟨l,seen,only⟩
  have g := gr.restrict (a.trans (insert_subset_insert x s.ws))
  obtain ⟨c,proper,bound⟩ := g.side_weight j all mn xr mx
  exact ⟨R,c,a,xr,j,g.minimal_side j all mn xr mx,proper,all,bound⟩

theorem return_alternatives {R : Names} (extra : Additional p d y C S x)
    (ret : ReturnSet p d L W x R c')
    (all : ∀ k, PrivateAt L P (f 0) k → (∀ t ∈ W, ¬L k t) → L k x) :
    (∀ k ∈ d.A, ∃ t ∈ P ∪ R, d.G.Adj t k) ∨
    ((∀ k ∈ d.A, ∃ t ∈ insert j (P ∪ R), d.G.Adj t k) ∧
      ∃ k, PrivateAt L P (f n) k ∧ ∀ t ∈ insert x W, ¬L k t) := by
  have actual (u) (m : u ∈ insert j (insert x W)) (k) (h : k ∈ misses d P) (e : L k u) :
      d.G.Adj u k := by
    by_cases eq : u = x
    · subst u
      exact extra.actual s.setup.rules s.path s.ps h e
    have uw : u ∈ insert j W := by
      rw [insert_comm] at m
      exact (mem_insert.mp m).resolve_left eq
    have is : u ∈ S := by
      rcases mem_insert.mp uw with rfl|w
      · exact s.js
      exact s.ws w
    obtain ⟨v,b,l⟩ := s.path.full k h.1
    have bad : v ∈ exceptional d p.q y k :=
      by_contra fun o => h.2 _ b (s.path.actual k h.1 _ b l o)
    exact s.setup.rules.actual u (s.inside is) k e (avoids (s.safe _ uw) h.1 ⟨v,b,bad⟩)
  have claim (k) (h : k ∈ misses d (P ∪ R)) :
      PrivateAt L P (f n) k ∧ (∀ t ∈ insert x W, ¬L k t) ∧ d.G.Adj j k := by
    have m : k ∈ misses d P := ⟨h.1,fun _ b => h.2 _ (mem_union_left _ b)⟩
    have no (t) (b : t ∈ insert x W) (e : L k t) : False := by
      obtain ⟨u,w,y⟩ := ret.cover k ⟨t,b,e⟩
      exact h.2 _ (mem_union_right _ w) (actual u (mem_insert_of_mem (ret.sub w)) k m y)
    have off (t) (b : t ∈ W) := no t (mem_insert_of_mem b)
    obtain ⟨v,a,e,only⟩ := s.path.private_miss m
    rcases mem_insert.mp a with rfl|q
    · exact (no _ (mem_insert_self _ _) (all k ⟨e,only⟩ off)).elim
    obtain rfl := mem_singleton.mp q
    have b : PrivateAt L P (f n) k := ⟨e,only⟩
    have hit := (s.cover k b).resolve_right fun ⟨_,m,e⟩ => off _ (mem_erase.mp m).2 e
    exact ⟨b,no,actual _ (mem_insert_self _ _) _ m hit⟩
  by_cases full : ∀ k ∈ d.A, ∃ t ∈ P ∪ R, d.G.Adj t k
  · exact Or.inl full
  push Not at full
  obtain ⟨k,h,no⟩ := full
  obtain ⟨b,off,_⟩ := claim k ⟨h,no⟩
  refine Or.inr ⟨?_,k,b,off⟩
  intro l m
  by_cases seen : ∃ t ∈ P ∪ R, d.G.Adj t l
  · obtain ⟨t,w,e⟩ := seen
    exact ⟨t,mem_insert_of_mem w,e⟩
  push Not at seen
  exact ⟨_,mem_insert_self _ _,(claim l ⟨m,seen⟩).2.2⟩
end Designations
end
end AHC.State.Sample
