import AsymptoticHadwiger.Surviving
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

theorem miss_data (m : l ∈ misses d S) :
    PrivateAt L P (f 0) l ∧ f 0 ∈ exceptional d p.q y l ∧
    (∀ t ∈ W, ¬L l t) ∧
    (∀ t ∈ I₀.erase (f 0), ¬L l t ∧ t ∉ exceptional d p.q y l) := by
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have priv := s.label (i':=l) ⟨m.1,fun _ b => m.2 _ (mem_erase.mp b).2⟩
  have bad : f 0 ∈ exceptional d p.q y l := by_contra fun e =>
    m.2 _ (s.ps a) (s.path.actual _ m.1 _ a priv.1 e)
  have no (t) (b : t ∈ I₀.erase (f 0)) : t ∉ exceptional d p.q y l := by
    have num := s.sampled.separate _ (s.first.trans (erase_subset _ _)) s.ind0 l m.1
    exact fun h => (mem_erase.mp b).1 (card_le_one.mp num _
      (mem_inter.mpr ⟨(mem_erase.mp b).2,h⟩) _ (mem_inter.mpr ⟨s.at0,bad⟩))
  refine ⟨priv,bad,?_,fun t b => ⟨?_,no t b⟩⟩
  · intro t m' e
    exact m.2 _ (s.ws m') (s.setup.rules.actual _ (s.inside (s.ws m')) _ e
      (avoids (s.safe t (mem_insert_of_mem m')) m.1 ⟨_,a,bad⟩))
  intro e
  have sub := (mem_erase.mp (s.first (mem_erase.mp b).2)).2
  exact m.2 _ sub (s.setup.rules.actual _ (s.inside sub) _ e (no t b))

variable {A' : Set ℕ}
variable (row : Surviving p d y L C S T (f 0) v A')
include row

theorem private_tests
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (gain : excess p d (S.erase j) (I₀.erase (f 0)) = -l₀)
    (keep : misses d S ∪ J' ⊆ A') (size : S.card + 3 ≤ ⌈6/δ⌉₊)
    (sub : K ⊆ T) (touch : ∀ t ∈ K, d.G.Adj (f 0) t)
    (off : ∀ t ∈ K, ∀ u ∈ I₀.erase (f 0), ¬d.G.Adj u t)
    (m : l ∈ misses d S) (u : PrivateAt L K x l) (xk : x ∈ K) :
    (∑ t ∈ K.erase x, rounded p d t) < rounded p d x + l₀ ∧
    (K.card ≤ 3 → (∑ t ∈ K.erase x, rounded p d t) < l₀) := by
  obtain ⟨pa,bad,_,clear⟩ := s.miss_data m
  have a := s.path.line.inside 0 (Nat.zero_le _)
  have adj := (row.extra x (sub xk)).actual s.setup.rules s.path s.ps
    (i:=l) ⟨m.1,fun t h => m.2 t (s.ps h)⟩ u.1
  let Z := I₀.erase (f 0) ∪ K.erase x
  have zs : Z ⊆ S ∪ K := union_subset_union
    ((erase_subset _ _).trans (s.first.trans (erase_subset _ _))) (erase_subset _ _)
  have into : S ∪ K ⊆ C := union_subset s.inside (fun _ h => (row.extra _ (sub h)).inside)
  have silent (t) (h : t ∈ Z) : ¬L l t ∧ t ∉ exceptional d p.q y l := by
    rcases mem_union.mp h with p|k
    · exact clear _ p
    obtain ⟨ne,b⟩ := mem_erase.mp k
    exact ⟨fun v => ne (u.2 _ b v),
      avoids (row.extra t (sub b)).safe m.1 ⟨_,s.ps a,bad⟩⟩
  have low := mul_le_mul_of_nonneg_right p.hl
    (sum_nonneg (f:=rounded p d) (s:=K.erase x) (fun _ b =>
      (p.hb.trans (vld.rounded_lower room
        (s.setup.rules.sub (row.extra _ (sub (mem_erase.mp b).2)).inside))).le))
  constructor
  · have h := s.project_growth row test vld room gain sub touch off (erase_subset x K)
      m.1 (keep (Or.inl m)) ⟨_,mem_union_right _ xk,adj⟩
      (fun t b e => (silent _ b).1 (s.setup.rules.sees _ (into (zs b)) _ m.1 e))
      (fun t b => (silent _ b).2)
    linarith only [h,low,add_sum_erase K (rounded p d) xk]
  intro few
  have bound := (card_union_le S K).trans ((Nat.add_le_add_left few _).trans size)
  obtain ⟨q,eq⟩ := s.setup.pat.copy _ into bound l m.1
  have active := s.setup.pat.active q.property
  have actual := s.setup.rules.actual _ (s.setup.sub a) q.val
    ((eq _ (mem_union_left _ (s.ps a))).mpr pa.1) (s.setup.safe _ q.property _ (s.setup.sub a))
  have h := s.project_growth row test vld room gain ((erase_subset x _).trans sub)
    (fun _ h => touch _ (mem_erase.mp h).2) (fun _ h => off _ (mem_erase.mp h).2)
    Subset.rfl active (keep (Or.inr q.property)) ⟨_,mem_union_left _ (s.pj a),actual⟩
    (fun t b e => (silent _ b).1 ((eq _ (zs b)).mp
      (s.setup.rules.sees _ (into (zs b)) q.val active e)))
    (fun t b => s.setup.safe _ q.property _ (into (zs b)))
  linarith only [h,low]

theorem row_miss
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (gain : excess p d (S.erase j) (I₀.erase (f 0)) = -l₀)
    (pos : 0 < H₀) (keep : misses d S ∪ J' ⊆ A') (size : S.card + 3 ≤ ⌈6/δ⌉₊)
    (prev : SubstituteConclusions U p d y z L C P W S f n g) :
    ∃ i ∈ misses d S, ∀ t ∈ adjacentSet d T (f 0), ¬L i t := by
  obtain ⟨l,m,_⟩ := s.missed test vld room
  have non : (misses d S).Nonempty := ⟨_,m⟩
  have no (x) (b : x ∈ adjacentSet d T (f 0)) (meet : Path.Meets L (misses d S) {x}) :
      False := by
    obtain ⟨k,e⟩ := mem_filter.mp b
    refine row.omitted x k ⟨row.extra x k,e,fun i h => ?_⟩
    obtain ⟨u,r,a⟩ := meet i h
    exact mem_singleton.mp r ▸ a
  by_contra! all
  apply no_small_cover (w:=rounded p d) non s.gains.slack no _ all
  intro K sub meet pri
  have kt : K ⊆ T := sub.trans (filter_subset _ _)
  have touch (t) (m : t ∈ K) := (mem_filter.mp (sub m)).2
  have low := s.cover_weight row test vld room kt touch meet
  refine ⟨by linarith only [low,pos,s.gains.first],?_⟩
  have off (t) (h : t ∈ K) (u) (b : u ∈ I₀.erase (f 0)) : ¬d.G.Adj u t := by
    obtain ⟨i,m,w⟩ := pri t h
    obtain ⟨a,_,q,_⟩ := s.miss_data m
    apply prev.1 t (row.extra _ (kt h)) (touch _ h) ⟨i,a,q,w.1⟩ u
    obtain ⟨n,e⟩ := mem_erase.mp b
    exact (mem_union.mp (s.even0 e)).elim
      (fun k => mem_union_left _ (mem_erase.mpr ⟨n,k⟩)) (mem_union_right _)
  intro x h
  obtain ⟨k,m,y⟩ := pri x h
  exact s.private_tests row test vld room gain keep size kt touch off m y h
end Designations
end
end AHC.State.Sample
