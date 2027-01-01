import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.ShortConnection
import AsymptoticHadwiger.NoNewContact
import AsymptoticHadwiger.Substitutes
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

namespace Designations
variable (s : Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g)
include s


variable {l : ℕ}

/-- On the lighter substitute the profile is contained in that of the original end. -/
theorem lighter (gr : Growth d.G (insert v S) (rounded p d) L (p.L-1))
    (av : d.G.Adj (f 0) v) (small : rounded p d v ≤ rounded p d (f 0)) :
    ∀ k, L k v → L k (f 0) := by
  intro k b
  by_contra miss
  have a : f 0 ∈ insert v S := mem_insert_of_mem (s.ps (s.path.line.inside 0 (Nat.zero_le _)))
  have t := gr.heavier a (mem_insert_self _ _) av miss b
  exact small.not_gt ((lt_mul_of_one_lt_left (gr.positive _ a) gr.factor).trans t)

theorem avoids_return (gr : Growth d.G (insert v (insert x S)) (rounded p d) L (p.L-1))
    (av : d.G.Adj (f 0) v) (xv : d.G.Adj x v)
    (vo : v ∉ S) (xo : x ∉ S)
    (priv : PrivateAt L P (f 0) l) (off : ∀ t ∈ W, ¬L l t)
    (seen : L l v) (miss : ¬L l x)
    (inc : ∀ k, L k v → L k (f 0)) (less : ∀ k, L k x → L k v) :
    ∀ t ∈ W, ¬d.G.Adj t x := by
  intro t m e
  obtain ⟨leaf,_,_⟩ := s.path.line.ends s.path.eq s.path.len s.path.growth s.path.left s.path.right
  obtain ⟨c,col⟩ := s.path.line.colours
  rw [s.path.eq] at col
  obtain ⟨j₁,j₂,_,bp⟩ := leaf.replace_end col s.out s.attach
  have a := leaf.left.1
  have b := leaf.right.1
  have va (k) (h : PrivateAt L P (f n) k) : ¬L k v :=
    fun u => leaf.diff (h.2 _ a (inc k u))
  have ij : L i j := (s.cover i s.priv).resolve_right
    (fun ⟨_,h,l⟩ => s.miss _ (mem_erase.mp h).2 l)
  obtain ⟨q,hq,nq⟩ := s.part
  obtain ⟨w,hw,rw⟩ := (s.cover q hq).resolve_left nq
  let B := insert j (P.erase (f n))
  have sub : B ⊆ S := insert_subset s.js ((erase_subset _ _).trans s.ps)
  have dis : Disjoint B (insert v (insert x W)) :=
    disjoint_insert_right.mpr ⟨fun k => vo (sub k),disjoint_insert_right.mpr
      ⟨fun k => xo (sub k),s.dis.mono_left (insert_subset_insert _ (erase_subset _ _))⟩⟩
  have gs := gr.restrict (union_subset (sub.trans ((subset_insert x _).trans
    (subset_insert v _))) (insert_subset_insert v (insert_subset_insert x s.ws)))
  have pa : PrivateAt L B (f 0) l := by
    refine ⟨priv.1,fun y m h => priv.2 y ?_ h⟩
    exact (mem_erase.mp ((mem_insert.mp m).resolve_left
      (fun e => leaf.diff.symm (priv.2 _ b (s.inc _ (e ▸ h)))))).2
  have pi : PrivateAt L B j i := by
    refine ⟨ij,fun y m h => (mem_insert.mp m).resolve_right fun e => ?_⟩
    exact (mem_erase.mp e).1 (s.priv.2 _ (mem_erase.mp e).2 h)
  have no : ∀ y ∈ insert v (insert x W), ¬L i y := by
    simp only [forall_mem_insert]
    exact ⟨va i s.priv,fun e => va i s.priv (less _ e),s.miss⟩
  exact gs.no_new_contact (x:=j) j₁ bp j₂ (s.con.add m e) av
    (mem_insert_of_mem (mem_erase.mpr ⟨leaf.diff,a⟩)) (mem_insert_self _ _) xv
    (mem_erase.mpr ⟨fun e => s.out (e ▸ a),mem_insert_self _ _⟩) dis pa seen
    (by simp only [forall_mem_insert]; exact ⟨miss,off⟩) pi no (hq.off_end nq)
    (va q hq) w (mem_insert_of_mem (mem_erase.mp hw).2) rw

theorem avoids_suffix (gr : Growth d.G (insert v (insert x S)) (rounded p d) L (p.L-1))
    (mn : ∀ T ⊆ insert v (insert x P), Joined d.G T → Path.Meets L ↑d.A T → P.card ≤ T.card)
    (xv : d.G.Adj x v) (vo : v ∉ S)
    (priv : PrivateAt L P (f 0) l) (seen : L l v) (miss : ¬L l x)
    (all : ∀ k, PrivateAt L P (f 0) k → L k v)
    (nv : ¬L i v) (nx : ¬L i x) :
    ∀ k, k ≤ n → d.G.Adj (f k) x → k ≤ 2 := by
  intro k kn e
  by_contra! large
  have path := s.path
  obtain ⟨leaf,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  obtain ⟨Z,sub,bz,jz,sz,mem⟩ := path.line.suffix path.eq path.len path.growth
    path.left path.right (show 3 ≤ n by omega)
  let T := insert v (insert x (P.erase (f 0)))
  have mb : Marked L T (f n) := by
    refine ⟨i,s.priv.1,fun u m h => s.priv.2 _ ?_ h⟩
    exact (mem_erase.mp ((mem_insert.mp ((mem_insert.mp m).resolve_left
      (fun e => nv (e ▸ h)))).resolve_left (fun e => nx (e ▸ h)))).2
  have mv : Marked L T v := by
    refine ⟨l,seen,fun u m h => (mem_insert.mp m).resolve_right fun t => ?_⟩
    obtain ⟨ne,r⟩ := mem_erase.mp ((mem_insert.mp t).resolve_left (fun e => miss (e ▸ h)))
    exact ne (priv.2 _ r h)
  have full : Path.Meets L ↑d.A T := by
    intro a h
    by_cases found : ∃ y ∈ P.erase (f 0), L a y
    · obtain ⟨y,u,w⟩ := found
      exact ⟨y,mem_insert_of_mem (mem_insert_of_mem u),w⟩
    have only (y) (m : y ∈ P) (e : L a y) : y = f 0 :=
      by_contra fun n => found ⟨y,mem_erase.mpr ⟨n,m⟩,e⟩
    obtain ⟨y,u,w⟩ := path.full a h
    exact ⟨_,mem_insert_self _ _,all a ⟨only _ u w ▸ w,only⟩⟩
  have gs := gr.restrict (insert_subset_insert v (insert_subset_insert x
    ((erase_subset (f 0) P).trans s.ps)))
  exact gs.detour_length (leaf.left.delete leaf.joined) (sub bz)
    (fun m => vo (s.ps m)) xv mb mv full mn sub bz jz sz _ (mem k large kn) e

/-- Lemma 19(ii). Here x is the vertex called u₀ in the manuscript. -/
theorem missing_neighbour
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (mn : ∀ T ⊆ C, Sampled d p.q y T → Joined d.G T → Path.Meets L ↑d.A T → P.card ≤ T.card)
    (size : S.card + 2 ≤ ⌈6/δ⌉₊)
    (member : Substitute p d y L C S (f 0) v)
    (all : ∀ k, PrivateAt L P (f 0) k → L k v)
    (small : rounded p d v ≤ rounded p d (f 0))
    (extra : Additional p d y C S x) (sample : Sampled d p.q y (insert v (insert x S)))
    (xv : d.G.Adj x v)
    (priv : PrivateAt L P (f 0) l) (off : ∀ t ∈ W, ¬L l t) (miss : ¬L l x) :
    (∀ t ∈ W, ¬d.G.Adj t x) ∧ (∀ k, k ≤ n → d.G.Adj (f k) x → k ≤ 2) ∧
    (d.G.Adj x j → d.G.Adj x (f n)) := by
  obtain ⟨ev,av,_⟩ := member
  have sub := insert_subset ev.inside (insert_subset extra.inside s.inside)
  have bound := (card_insert_le v (insert x S)).trans
    ((Nat.add_le_add_right (card_insert_le x S) 1).trans size)
  have gr := s.setup.rules.effective_growth test vld room (by linarith only [s.gains.factor])
    sample sub s.setup.pat s.setup.safe bound
  have inc := s.lighter (s.extra_growth test vld room ev) av small
  have xv' : x ∈ insert v (insert x S) := mem_insert_of_mem (mem_insert_self _ _)
  have vv : v ∈ insert v (insert x S) := mem_insert_self _ _
  have seen := all l priv
  have less (k) (h : L k x) : L k v :=
    by_contra fun e => gr.different_profiles xv' vv h e seen miss xv
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have b := s.path.line.inside n le_rfl
  have ne : f 0 ≠ f n := fun e => (Nat.ne_of_gt s.path.len)
    (s.path.line.inj n le_rfl 0 (Nat.zero_le _) e.symm)
  have va (k) (h : PrivateAt L P (f n) k) : ¬L k v :=
    fun t => ne (h.2 _ a (inc k t))
  have nv := va i s.priv
  have nx : ¬L i x := fun t => nv (less _ t)
  refine ⟨s.avoids_return gr av xv ev.out extra.out priv off seen miss inc less,
    s.avoids_suffix gr ?_ xv ev.out priv seen miss all nv nx,?_⟩
  · intro T t
    have inside := t.trans (insert_subset_insert v (insert_subset_insert x s.ps))
    exact mn T (inside.trans sub) (sample.mono inside)
  intro e
  have ij : L i j := (s.cover i s.priv).resolve_right
    (fun ⟨_,h,l⟩ => s.miss _ (mem_erase.mp h).2 l)
  obtain ⟨q,hq,nq⟩ := s.part
  have nb : ¬L l (f n) := fun t => ne.symm (priv.2 _ b t)
  have nj : ¬L l j := fun t => nb (s.inc l t)
  have js : j ∈ insert v (insert x S) := mem_insert_of_mem (mem_insert_of_mem s.js)
  have bs : f n ∈ insert v (insert x S) := mem_insert_of_mem (mem_insert_of_mem (s.ps b))
  exact gr.four_chord vv xv' js bs xv.symm e s.edge.symm
    (gr.different_profiles vv js seen nj ij nv) seen miss nj nb hq.1
    (va q hq) (fun t => va q hq (less _ t)) nq

end Designations
open Filter

/-- The three restrictions in Lemma 19(ii), with the minimum order and
pattern budget of the two paths in the enlarged domain. -/
theorem connections_ii_of_rates (hd : 0 < δ) (hs : δ ≤ 0.01) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W S : Names} {J : Set ℕ} {f : ℕ → ℕ}
      {n i j u : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ},
    Designations p d y δ L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    (∀ T ⊆ C, Sampled d p.q y T → Joined d.G T → Path.Meets L ↑d.A T → P.card ≤ T.card) →
    S.card + 2 ≤ ⌈6/δ⌉₊ →
    ∀ {v x : ℕ}, Substitute p d y L C S (f 0) v → rounded p d v ≤ rounded p d (f 0) →
    Additional p d y C S x → Sampled d p.q y (insert v (insert x S)) → d.G.Adj x v →
    (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ ¬L l x) →
    (∀ t ∈ W, ¬d.G.Adj t x) ∧ (∀ k, k ≤ n → d.G.Adj (f k) x → k ≤ 2) ∧
    (d.G.Adj x j → d.G.Adj x (f n)) := by
  filter_upwards [rates₀.big,rates₀.room hd hs,substitutes_lemma_of_rates hd hs rates₀]
    with t big room prev
  intro ht p y F U d vld small L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g s
    mn size v x member low extra sample edge h
  obtain ⟨l,priv,off,miss⟩ := h
  have sz := (scale_budget hd hs ht big small).2.2.2.2.2
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have test : TestBounds p y (scale t) := by rw [ey]; exact test_bounds hd ht big sz
  have all := ((prev ht vld small s).2.1 v (mem_filter.mpr ⟨member.1.inside,member⟩)).1
  exact s.missing_neighbour test vld (room ht) mn size member all low extra sample edge
    priv off miss

theorem connections_ii (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W S : Names} {J : Set ℕ} {f : ℕ → ℕ}
      {n i j u : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ},
    Designations p d y δ L C P W S J f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    (∀ T ⊆ C, Sampled d p.q y T → Joined d.G T → Path.Meets L ↑d.A T → P.card ≤ T.card) →
    S.card + 2 ≤ ⌈6/δ⌉₊ →
    ∀ {v x : ℕ}, Substitute p d y L C S (f 0) v → rounded p d v ≤ rounded p d (f 0) →
    Additional p d y C S x → Sampled d p.q y (insert v (insert x S)) → d.G.Adj x v →
    (∃ l, PrivateAt L P (f 0) l ∧ (∀ t ∈ W, ¬L l t) ∧ ¬L l x) →
    (∀ t ∈ W, ¬d.G.Adj t x) ∧ (∀ k, k ≤ n → d.G.Adj (f k) x → k ≤ 2) ∧
    (d.G.Adj x j → d.G.Adj x (f n)) :=
  connections_ii_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))
end
end AHC.State.Sample
