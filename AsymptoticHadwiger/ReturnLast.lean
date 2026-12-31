import AsymptoticHadwiger.ReturnAttached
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

variable {c' c'' : ℕ → Bool} {l : ℕ} {R₀ : Names}

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


/-- Start at b and stop at the first contact with R. -/
theorem return_prefix
    (gr : Growth d.G (insert x S) (rounded p d) L (p.L-1))
    (ret : ReturnSet p d L W x R₀ c') (out : x ∉ S)
    (col : Proper d.G (insert (f n) W) c'') (touch : ∃ t ∈ W, d.G.Adj t x)
    (priv : PrivateAt L P (f 0) l) (seen : L l x) (miss : ∀ t ∈ W, ¬L l t)
    (missing : ∃ k, PrivateAt L P (f n) k ∧ ∀ t ∈ insert x W, ¬L k t) :
    rounded p d (f n) < 2 * rounded p d x ∧
    ∃ T ⊆ W, Disjoint T R₀ ∧ Joined d.G (insert (f n) T ∪ R₀) ∧
      ∃ E ⊆ T, d.G.IsIndepSet ↑(insert (f n) E) ∧
        (∀ u ∈ insert (f n) E, ∀ v ∈ ReturnSet.even R₀ c' x, ¬d.G.Adj u v) ∧
        halfExcess p d T E > -endMargin p d P (parity f n 0) (f 0) := by
  have b := s.path.line.inside n le_rfl
  have by' := s.ps b
  have bw : f n ∉ W := disjoint_left.mp s.dis (mem_insert_of_mem b)
  have ne : f n ≠ x := fun e => out (e ▸ by')
  have diff : f n ≠ f 0 := fun e =>
    (Nat.ne_of_gt s.path.len) (s.path.line.inj n le_rfl 0 (Nat.zero_le _) e)
  have nb : ¬L l (f n) := fun e => diff (priv.2 _ b e)
  obtain ⟨k,hk,no⟩ := missing
  let M := insert x (insert (f n) W)
  have gp := gr.restrict (insert_subset_insert x (insert_subset by' s.ws))
  have mb : Marked L M (f n) := by
    refine ⟨k,hk.1,fun t m v => ?_⟩
    rw [show M = insert (f n) (insert x W) from insert_comm _ _ _] at m
    exact (mem_insert.mp m).resolve_right (fun h => no t h v)
  have mx : Marked L M x := by
    refine ⟨l,seen,fun t m v => (mem_insert.mp m).resolve_right fun h => ?_⟩
    exact miss t ((mem_insert.mp h).resolve_left (fun eq => nb (eq ▸ v))) v
  obtain ⟨w,m,e⟩ := s.link
  have j := s.con.add m e
  have br : f n ∉ R₀ := fun t => bw ((mem_insert.mp (ret.sub t)).resolve_left ne)
  obtain ⟨T,tw,dis,jt,jr,E,et,odd,ind,off⟩ := gp.prefix_sides j col touch ret.start br
    ret.sub ret.connected ret.delete ret.bip mb mx
  have cost := s.prefix_cost (gr.restrict (subset_insert _ _)) tw jt sdiff_subset odd
  obtain ⟨v,u,h⟩ := touch
  have bnd := (gp.private_route (j.add (mem_insert_of_mem u) h)
    (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _) mb mx ne).1
  refine ⟨bnd,T,tw,dis,jr,E,et,ind,off,?_⟩
  unfold halfExcess at cost ⊢
  linarith only [cost,sum_sdiff et (f:=rounded p d)]

theorem return_last
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (extra : Additional p d y C S x) (ret : ReturnSet p d L W x R₀ c')
    (off : ∀ t ∈ P, ¬d.G.Adj t x)
    (col : Proper d.G (insert (f n) W) c'') (touch : ∃ t ∈ W, d.G.Adj t x)
    (priv : PrivateAt L P (f 0) l) (seen : L l x) (miss : ∀ t ∈ W, ¬L l t)
    (full : ∀ k ∈ d.A, ∃ t ∈ insert j (P ∪ R₀), d.G.Adj t k)
    (missing : ∃ k, PrivateAt L P (f n) k ∧ ∀ t ∈ insert x W, ¬L k t) : False := by
  have gr := s.extra_growth test vld room extra
  obtain ⟨low,T,tw,dis,jt,E,et,ind,avoid,cost⟩ :=
    s.return_prefix gr ret extra.out col touch priv seen miss missing
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have b := s.path.line.inside n le_rfl
  have ne : f n ≠ f 0 := fun e =>
    (Nat.ne_of_gt s.path.len) (s.path.line.inj n le_rfl 0 (Nat.zero_le _) e)
  have side := parity_sides s.path.line s.path.eq
  have ep : parity f n 0 ⊆ P := side.cover ▸ subset_union_left
  let B := ReturnSet.even R₀ c' x
  have br : B ⊆ R₀ := filter_subset _ _
  have eb : d.G.IsIndepSet ↑(E ∪ B) :=
    independent_across (ind.mono (subset_insert _ _)) ret.ind
      (fun _ m => avoid _ (mem_insert_of_mem m))
  have together : d.G.IsIndepSet ↑(parity f n 0 ∪ (E ∪ B)) := by
    refine independent_across side.even eb ?_
    intro v m u t e
    rcases mem_union.mp t with h|h
    · have eq : v = f n := by_contra fun z =>
        s.off _ (mem_insert_of_mem (mem_erase.mpr ⟨z,ep m⟩)) _ (tw (et h)) e
      exact ind (mem_insert_self _ _) (mem_insert_of_mem h) (eq ▸ e.ne) (eq ▸ e)
    exact avoid _ (mem_insert_self _ _) _ h ((s.return_off ret off v (ep m) u (br h) e).1 ▸ e)
  have j1 := side.joined.add b s.edge
  have j2 := j1.common jt (mem_insert_of_mem b) (mem_union_left _ (mem_insert_self _ _))
  rw [show insert (f n) T ∪ R₀ = insert (f n) (T ∪ R₀) by rw [insert_union],
    union_insert,insert_eq_of_mem (mem_union_left _ (mem_insert_of_mem b))] at j2
  have ins : insert j P ∪ (T ∪ R₀) ⊆ insert x S :=
    union_subset ((insert_subset s.js s.ps).trans (subset_insert _ _))
      (union_subset ((tw.trans s.ws).trans (subset_insert _ _))
        (ret.sub.trans (insert_subset_insert x s.ws)))
  have fsub : insert j (P ∪ R₀) ⊆ insert j P ∪ (T ∪ R₀) := by
    rw [← insert_union]
    exact union_subset_union (Subset.refl (insert j P)) (show R₀ ⊆ T ∪ R₀ from subset_union_right)
  have h := test.full vld room (extra.sample.mono ins) j2
    (fun k m => by obtain ⟨u,c,e⟩ := full k m; exact ⟨_,fsub c,e⟩)
    (union_subset_union (ep.trans (subset_insert _ _)) (union_subset_union et br)) together
  have ds := disjoint_union_right.mpr ⟨s.dis.mono_right tw,s.return_disjoint extra ret⟩
  rw [sum_union (ds.mono (ep.trans (subset_insert _ _)) (union_subset_union et br)),
    sum_union (dis.mono et br),sum_union ds,sum_union dis,sum_insert s.out] at h
  have ab := (s.path.growth.private_route side.joined b a s.path.right s.path.left ne).1
  obtain ⟨q,hq,nq⟩ := s.part
  have gs := gr.restrict (subset_insert x S)
  have pj := gs.heavier s.js (s.ps b) s.edge.symm nq hq.1
  have pb := (lt_mul_of_one_lt_left (gs.positive _ s.js) gs.factor).trans pj
  have weight : rounded p d x ≤ halfExcess p d R₀ B := ret.weight
  unfold halfExcess at weight cost
  unfold endMargin at cost
  linarith only [weight,cost,ab,low,pb,h]
end Designations
end
end AHC.State.Sample
