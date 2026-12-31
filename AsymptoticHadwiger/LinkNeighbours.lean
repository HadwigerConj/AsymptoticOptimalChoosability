import AsymptoticHadwiger.LightLink
import AsymptoticHadwiger.ConnectionFirst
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

/-- Both applications of the same path argument in Lemma 19(i).
A connected set seen from x but not v cannot supply a label missing
at v when it misses the shared and unshared labels at the first end. -/
theorem link_labels
    (link : LightLink d.G T (rounded p d) L δ v x)
    (gr : Growth d.G (T ∪ S) (rounded p d) (restricted L J') (1+δ))
    (small : S.card + 2 ≤ ⌈6/δ⌉₊) (vc : v ∈ C) (xc : x ∈ C)
    (vo : v ∉ S) (all : ∀ k, PrivateAt L P (f 0) k → L k v)
    (sub : B ⊆ S) (conn : Joined d.G B) (off : ∀ t ∈ B, ¬d.G.Adj t v)
    (touch : ∃ t ∈ B, d.G.Adj t x) (seen : L l x) (no : ∀ t ∈ B, ¬L l t)
    (diff : ∃ k, PrivateAt L P (f 0) k ∧ ¬L k x ∧ ∀ t ∈ B, ¬L k t) :
    ∀ k, (∃ t ∈ B, L k t) → L k v := by
  obtain ⟨a,pa,miss,avoid⟩ := diff
  have lt : LightLink d.G T (rounded p d) (restricted L J') δ v x :=
    ⟨link.joined,link.left,link.right,link.ne,link.low,
      fun t h p q i => link.profiles t h p q i.val⟩
  let R := insert v (insert x S)
  have vr := mem_insert_self v (insert x S)
  have xr : x ∈ R := mem_insert_of_mem (mem_insert_self _ _)
  have br : B ⊆ R := sub.trans ((subset_insert x _).trans (subset_insert v _))
  have inside : R ⊆ C := insert_subset vc (insert_subset xc s.inside)
  have size : R.card ≤ ⌈6/δ⌉₊ := (card_insert_le _ _).trans
    ((Nat.add_le_add_right (card_insert_le _ _) 1).trans small)
  have copy := s.setup.pat.copy R inside size
  obtain ⟨j,ej⟩ := copy a (s.setup.rules.active v vc a (all a pa))
  obtain ⟨h,eh⟩ := copy l (s.setup.rules.active x xc l seen)
  have cmp := (gr.restrict subset_union_left).compare_light lt.joined lt.left lt.right
    lt.ne lt.low lt.profiles
  have hj := (ej _ vr).mpr (all a pa)
  have nj : ¬restricted L J' j x := fun e => miss ((ej _ xr).mp e)
  have inc := cmp.resolve_left fun h => nj (h _ hj)
  rintro k ⟨t,b,y⟩
  by_contra e
  obtain ⟨q,eq⟩ := copy k (s.setup.rules.active t (inside (br b)) k y)
  have nq : ¬restricted L J' q v := fun m => e ((eq _ vr).mp m)
  exact lt.contact (gr.restrict (union_subset_union Subset.rfl sub))
    conn off touch (fun t => vo (sub t)) hj nj
    (fun u m f => avoid _ m ((ej _ (br m)).mp f)) ((eh _ xr).mpr seen)
    (fun u m f => no _ m ((eh _ (br m)).mp f))
    ⟨t,b,(eq _ (br b)).mpr y⟩ nq (fun t => nq (inc _ t))

theorem link_neighbours
    (link : LightLink d.G T (rounded p d) L δ v x)
    (gr : Growth d.G (T ∪ S) (rounded p d) (restricted L J') (1+δ))
    (small : S.card + 2 ≤ ⌈6/δ⌉₊) (vc : v ∈ C) (xc : x ∈ C)
    (vo : v ∉ S) (all : ∀ k, PrivateAt L P (f 0) k → L k v)
    (inc : ∀ k, L k v → L k (f 0)) (extra : Additional p d y C S x)
    (priv : PrivateAt L P (f 0) l) (seen : L l x) (miss : ∀ t ∈ W, ¬L l t)
    (far : ∀ t ∈ (P.erase (f 0)).erase (f 1), ¬d.G.Adj t v)
    (off : ∀ t ∈ W, ¬d.G.Adj t v) :
    (∀ t ∈ (P.erase (f 0)).erase (f 1), ¬d.G.Adj t x) ∧
    ((∃ t ∈ W, d.G.Adj t x) → ∀ k, PrivateAt L P (f 0) k → (∀ t ∈ W, ¬L k t) → L k x) := by
  obtain ⟨leaf,left,_⟩ := s.path.line.ends s.path.eq s.path.len s.path.growth s.path.left s.path.right
  have va (k) (h : PrivateAt L P (f n) k) : ¬L k v :=
    fun e => leaf.diff (h.2 _ leaf.left.1 (inc k e))
  constructor
  · intro t m e
    have mn := s.setup.minimum x extra.inside (extra.sample.mono (insert_subset_insert x s.ps))
    obtain ⟨a,_,ha,nx⟩ := left.short_miss mn ⟨t,m,e⟩
    have sub := (erase_subset (f 1) (P.erase (f 0))).trans ((erase_subset _ _).trans s.ps)
    have no (k) (h : PrivateAt L P (f 0) k) :
        ∀ t ∈ (P.erase (f 0)).erase (f 1), ¬L k t := by
      intro t m l
      obtain ⟨ne,b⟩ := mem_erase.mp (mem_erase.mp m).2
      exact ne (h.2 _ b l)
    have b := mem_erase.mpr ⟨leaf.inner.symm,mem_erase.mpr ⟨leaf.diff.symm,leaf.right.1⟩⟩
    exact va i s.priv (s.link_labels link gr small vc xc vo all sub left.conn far ⟨_,m,e⟩ seen (no l priv)
      ⟨a,ha,nx,no a ha⟩ i ⟨_,b,s.priv.1⟩)
  intro touch k pk nk
  by_contra n
  obtain ⟨q,hq,nq⟩ := s.part
  obtain ⟨w,m,l⟩ := (s.cover q hq).resolve_left nq
  exact va q hq (s.link_labels link gr small vc xc vo all s.ws s.con off touch seen miss
    ⟨k,pk,n,nk⟩ q ⟨w,(mem_erase.mp m).2,l⟩)
end Designations
end
end AHC.State.Sample
