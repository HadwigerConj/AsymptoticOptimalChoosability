import AsymptoticHadwiger.Attachment
import AsymptoticHadwiger.HeavyPaths
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}


theorem Proper.avoid_pair (col : Proper G S c) (a b : ℕ)
    (pos : 0 ≤ h) (low : ∀ x ∈ S, 0 ≤ w x ∧ 2*w x ≤ h) :
    ∃ T ⊆ S, a ∉ T ∧ b ∉ T ∧ G.IsIndepSet ↑T ∧
      (∑ x ∈ S, w x) ≤ 2 * (∑ x ∈ T, w x) + h := by
  have erase (R : Finset ℕ) (sub : R ⊆ S) (t : ℕ) :
      2 * (∑ x ∈ R, w x) ≤ 2 * (∑ x ∈ R.erase t, w x) + h := by
    by_cases m : t ∈ R
    · linarith only [add_sum_erase R w m,(low _ (sub m)).2]
    rw [erase_eq_of_notMem m]
    linarith only [pos]
  have sub := (erase_subset b (S.erase a)).trans (erase_subset _ _)
  obtain ⟨T,s,i,l⟩ := (col.mono sub).heavy w
  refine ⟨T,s.trans sub,fun m => notMem_erase _ _ (mem_erase.mp (s m)).2,
    fun m => notMem_erase _ _ (s m),i,?_⟩
  linarith only [l,erase S Subset.rfl a,erase (S.erase a) (erase_subset _ _) b]

/-- Trim a connection between two sets to its first contacts, then
choose a heavier colour class after omitting those contacts. -/
theorem connect_light (left : Joined G X) (right : Joined G Y)
    (link : (∃ a ∈ X, ∃ b ∈ Y, G.Adj a b) ∨
      (Joined G S ∧ (∃ a ∈ S, ∃ x ∈ X, G.Adj a x) ∧ (∃ b ∈ S, ∃ y ∈ Y, G.Adj b y)))
    (pos : 0 ≤ h) (low : ∀ x ∈ S, 0 ≤ w x ∧ 2*w x ≤ h) :
    ∃ R ⊆ S, Joined G ((X ∪ Y) ∪ R) ∧ ∃ I ⊆ R, G.IsIndepSet ↑I ∧
      (∀ x ∈ I, ∀ y ∈ X ∪ Y, ¬G.Adj x y) ∧ (∑ x ∈ R, w x) ≤ 2 * (∑ x ∈ I, w x) + h := by
  rcases link with ⟨a,m,b,n,e⟩|⟨con,⟨a,m,t⟩,reach⟩
  · exact ⟨∅,empty_subset _,by simpa using left.union_edge right m n e,
      ∅,Subset.rfl,by simp [SimpleGraph.IsIndepSet],by simp,by simpa using pos⟩
  obtain ⟨B,s,j,u,_,b,k,eb,only⟩ := con.first m reach
  obtain ⟨R,r,c,v,⟨f,col⟩,z,l,ez,one⟩ := j.first k (P:=fun t => ∃ x ∈ X, G.Adj t x) ⟨a,u,t⟩
  obtain ⟨x,hx,ex⟩ := ez
  obtain ⟨y,hy,ey⟩ := eb
  have join := (left.union_edge c hx l ex.symm).union_edge right (mem_union_right _ v) hy ey
  rw [union_right_comm] at join
  have sub := r.trans s
  obtain ⟨I,i,no,avoid,ind,bnd⟩ := col.avoid_pair z b pos (fun _ m => low _ (sub m))
  refine ⟨R,sub,join,I,i,ind,?_,bnd⟩
  intro t m p n e
  rcases mem_union.mp n with g|g
  · exact no (one _ (i m) ⟨p,g,e⟩ ▸ m)
  exact avoid (only _ (r (i m)) ⟨p,g,e⟩ ▸ m)
end
end AHC.Path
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

variable {X : Names}

theorem TestBounds.full_across (test : TestBounds p y z) (vld : Extremal p F U d)
    (room : Room p) (left : Joined d.G X) (right : Joined d.G Y)
    (link : (∃ a ∈ X, ∃ b ∈ Y, d.G.Adj a b) ∨
      (Joined d.G T ∧ (∃ a ∈ T, ∃ x ∈ X, d.G.Adj a x) ∧ (∃ b ∈ T, ∃ y ∈ Y, d.G.Adj b y)))
    (pos : 0 ≤ h) (low : ∀ x ∈ T, 2*rounded p d x ≤ h)
    (dis : Disjoint T (X ∪ Y)) (sample : Sampled d p.q y ((X ∪ Y) ∪ T))
    (full : ∀ i ∈ d.A, ∃ x ∈ X ∪ Y, d.G.Adj x i)
    (sub : I ⊆ X ∪ Y) (ind : d.G.IsIndepSet ↑I) :
    excess p d (X ∪ Y) I < h := by
  have nonneg (x) (m : x ∈ T) := (p.hb.trans (vld.rounded_lower room
    (sample.sub (mem_union_right _ m)))).le
  obtain ⟨R,r,j,B,b,i,off,heavy⟩ :=
    connect_light left right link pos (fun x m => ⟨nonneg x m,low x m⟩)
  have sd := dis.mono_left r
  have idis : Disjoint B I := sd.mono b sub
  have test' := test.full_factor vld room (sample.mono (union_subset_union Subset.rfl r))
    j (fun k m => by obtain ⟨u,l,e⟩ := full k m; exact ⟨u,mem_union_left _ l,e⟩)
    (union_subset (b.trans subset_union_right) (sub.trans subset_union_left))
    (independent_across i ind (fun x m y n => off x m y (sub n)))
  rw [sum_union idis,sum_union sd.symm] at test'
  have lamp := mul_le_mul_of_nonneg_right p.hl
    (sum_nonneg (s:=B) (fun _ m => nonneg _ (r (b m))))
  unfold excess
  linarith only [test',lamp,heavy]

structure Connection (p : Params) (d : Data) (y : ℝ) (S T : Names) (v x : ℕ) (h : ℝ) : Prop where
  sample : Sampled d p.q y (insert v (insert x S) ∪ T)
  dis : Disjoint T (insert v (insert x S))
  low : ∀ t ∈ T, 2*rounded p d t ≤ h
  join : d.G.Adj v x ∨
    (Joined d.G T ∧ (∃ t ∈ T, d.G.Adj t v) ∧ (∃ t ∈ T, d.G.Adj t x))

theorem Connection.bound (link : Connection p d y S T v x h)
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (pos : 0 ≤ h) (left : Joined d.G X) (right : Joined d.G Y)
    (vx : v ∈ X) (xy : x ∈ Y) (inside : X ∪ Y ⊆ insert v (insert x S))
    (full : ∀ i ∈ d.A, ∃ x ∈ X ∪ Y, d.G.Adj x i)
    (sub : I ⊆ X ∪ Y) (ind : d.G.IsIndepSet ↑I) :
    excess p d (X ∪ Y) I < h := by
  refine test.full_across vld room left right ?_ pos link.low (link.dis.mono_right inside)
    (link.sample.mono (union_subset_union inside Subset.rfl)) full sub ind
  rcases link.join with e|⟨j,⟨t,m,a⟩,u,n,b⟩
  · exact Or.inl ⟨_,vx,_,xy,e⟩
  exact Or.inr ⟨j,⟨_,m,_,vx,a⟩,u,n,_,xy,b⟩

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


/-- At the scale of the last end, the partial vertex weighs more
than the cost of joining the two sets. -/
theorem partial_lower (gr : Growth d.G S (rounded p d) L (p.L-1)) :
    δ * rounded p d (f n) < rounded p d j := by
  have path := s.path
  obtain ⟨leaf,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have m := mem_erase.mpr ⟨path.penultimate.2,leaf.right.2.1⟩
  have gj := gr.restrict (insert_subset s.js s.ps)
  have ij : L i j := (s.cover i s.priv).resolve_right
    (fun ⟨_,h,l⟩ => s.miss _ (mem_erase.mp h).2 l)
  have t := mem_erase.mpr ⟨path.penultimate.2,mem_erase.mpr ⟨leaf.other,leaf.right.2.1⟩⟩
  have lo := path.attachment_lower gj s.out s.priv ij (Or.inr rfl)
    ⟨_,t,(s.attach _ m).mpr rfl⟩
  have even : f n ∈ parity f n 0 :=
    in_parity.mpr ⟨n,le_rfl,even_length (path.line.number path.growth path.len
      path.left path.right).toHyp,rfl⟩
  have a : f 0 ∈ parity f n 0 := in_parity.mpr ⟨0,Nat.zero_le _,rfl,rfl⟩
  have sides := parity_sides path.line path.eq
  have ep : parity f n 0 ⊆ P := sides.cover ▸ subset_union_left
  have sub := (erase_subset (f 0) _).trans ep
  obtain ⟨k,seen,only⟩ := path.left
  have h := path.growth.grow P Subset.rfl leaf.joined k ⟨_,leaf.left.1,seen⟩ _ sub
    (sides.even.mono (show (↑((parity f n 0).erase (f 0)) : Set ℕ) ⊆ ↑(parity f n 0)
      from erase_subset _ _))
    (fun v m l => (mem_erase.mp m).1 (only v (sub m) l))
  rw [s.setup.rate] at h
  have b := single_le_sum (f:=rounded p d) (fun _ m => (path.growth.positive _ (sub m)).le)
    (mem_erase.mpr ⟨leaf.diff.symm,even⟩)
  linarith only [lo,h,s.heavier_end gr,add_sum_erase (parity f n 0) (rounded p d) a,
    mul_le_mul_of_nonneg_left b s.setup.pos.le]

theorem no_partial_edge {l : ℕ}
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (member : Substitute p d y L C S (f 0) v) (small : rounded p d v ≤ rounded p d (f 0))
    (extra : Additional p d y C S x) (outside : ¬Substitute p d y L C S (f 0) x)
    (priv : PrivateAt L P (f 0) l) (seen : L l x)
    (link : Connection p d y S T v x (δ * rounded p d (f n))) (ne : v ≠ x)
    (far : ∀ t ∈ P.erase (f 0), ¬d.G.Adj t x)
    (off : ∀ t ∈ W, ¬d.G.Adj t x) : ¬d.G.Adj x j := by
  intro edge
  obtain ⟨ev,av,see⟩ := member
  have gr := s.extra_growth test vld room extra
  have gx := gr.restrict (subset_insert x S)
  obtain ⟨inc,sub⟩ := s.partial_attachment gr extra priv seen edge
  have ax : ¬d.G.Adj (f 0) x := fun e => outside (sub e)
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have b := s.path.line.inside n le_rfl
  have neq : f n ≠ f 0 := fun e =>
    (Nat.ne_of_gt s.path.len) (s.path.line.inj n le_rfl 0 (Nat.zero_le _) e)
  have nj : ¬L l j := fun e => neq (priv.2 _ b (s.inc _ e))
  have more := gr.heavier (mem_insert_of_mem s.js) (mem_insert_self _ _) edge.symm nj seen
  have cost := (s.partial_lower gx).trans
    ((lt_mul_of_one_lt_left (gx.positive _ s.js) gr.factor).trans more)
  have pos := mul_nonneg s.setup.pos.le (gx.positive _ (s.ps b)).le
  let X := insert v (S.erase j)
  have vc : v ∈ X := mem_insert_self _ _
  have ins : X ∪ {x} ⊆ insert v (insert x S) :=
    union_subset (insert_subset_insert v ((erase_subset _ _).trans (subset_insert _ _)))
      (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _)))
  have full (k) (m : k ∈ d.A) : ∃ t ∈ X ∪ {x}, d.G.Adj t k := by
    by_cases h : ∃ t ∈ S.erase j, d.G.Adj t k
    · obtain ⟨t,r,e⟩ := h
      exact ⟨t,mem_union_left _ (mem_insert_of_mem r),e⟩
    push Not at h
    have missed : k ∈ misses d P := ⟨m,fun _ n => h _ (s.pj n)⟩
    by_cases e : d.G.Adj j k
    · exact ⟨_,mem_union_right _ (mem_singleton_self _),extra.actual s.setup.rules s.path
        s.ps missed (inc k (s.setup.rules.sees j (s.inside s.js) k m e))⟩
    have no : k ∈ misses d S := ⟨m,fun t b f =>
      h _ (mem_erase.mpr ⟨fun eq => e (eq ▸ f),b⟩) f⟩
    exact ⟨_,mem_union_left _ vc,ev.actual s.setup.rules s.path s.ps missed (see k no)⟩
  have ind : d.G.IsIndepSet ↑(I₀ ∪ {x}) := by
    refine independent_across s.ind0 (by simp [SimpleGraph.IsIndepSet]) ?_
    intro t h u hx e
    obtain rfl := mem_singleton.mp hx
    rcases mem_union.mp (s.even0 h) with m|m
    · have sides := parity_sides s.path.line s.path.eq
      have ep : parity f n 0 ⊆ P := sides.cover ▸ subset_union_left
      exact far t (mem_erase.mpr ⟨fun eq => ax (eq ▸ e),ep m⟩) e
    exact off _ m e
  have jn : Joined d.G X := s.del.add (s.pj a) av
  have h := link.bound test vld room pos jn (.single x) vc (mem_singleton_self _) ins full
    (union_subset_union (s.first.trans (subset_insert _ _)) Subset.rfl) ind
  have xv : x ∉ X := fun m => extra.out (mem_erase.mp ((mem_insert.mp m).resolve_left ne.symm)).2
  have xi : x ∉ I₀ := fun m => extra.out (mem_erase.mp (s.first m)).2
  have vo : v ∉ S.erase j := fun m => ev.out (mem_erase.mp m).2
  have large := s.gains.large
  unfold excess at h large
  rw [union_singleton,union_singleton,sum_insert xi,sum_insert xv] at h
  unfold X at h
  rw [sum_insert vo] at h
  have r := lt_mul_of_one_lt_left (gr.positive _ (mem_insert_self _ _)) gr.factor
  linarith only [large,h,cost,r,small,add_sum_erase S (rounded p d) s.js]
end Designations
end
end AHC.State.Sample
