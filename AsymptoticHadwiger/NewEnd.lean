import AsymptoticHadwiger.Repair
import AsymptoticHadwiger.TwoCopies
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

variable {l : ℕ}

/-- The data of Cᵥ used to apply Lemma 12 in Section 10. Here N
is Cᵥ, I is the first designation including v, and j is the partial vertex. -/
structure NewEnd (p : Params) (d : Data) (y : ℝ) (L : ℕ → ℕ → Prop)
    (C N I : Names) (v j : ℕ) (e : ℝ) (J : Set ℕ) (k : ℕ) : Prop where
  rules : ProfileRules p d y C L
  patterns : Patterns d L C J k
  avoid : ∀ i ∈ J, ∀ t ∈ C, t ∉ exceptional d p.q y i
  small : N.card + ⌈1+1/((p.L-1)-1)⌉₊ ≤ k
  sub : N ⊆ C
  connected : Joined d.G N
  del : Joined d.G (N.erase j)
  atV : v ∈ I
  first : I ⊆ N.erase j
  ind : d.G.IsIndepSet ↑I
  rate : 2 < p.L
  pos : 0 < e
  gain : 2*e < excess p d N I
  fixed : excess p d (N.erase j) (I.erase v) = -e
  priv : ∀ l ∈ misses d N, PrivateAt L N v l

namespace NewEnd
variable (s : NewEnd p d y L C N I v j l₀ J' k)
include s

theorem at_end : v ∈ N := (mem_erase.mp (s.first s.atV)).2

theorem exception (m : l ∈ misses d N) : v ∈ exceptional d p.q y l :=
  by_contra fun h => m.2 _ s.at_end
    (s.rules.actual _ (s.sub s.at_end) _ (s.priv _ m).1 h)

variable (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (sample : Sampled d p.q y (N ∪ T)) (dis : Disjoint N T)
    (inside : T ⊆ C) (clean : ∀ x ∈ T, x ∉ exceptions d p.q y {v})
    (off : ∀ t ∈ I.erase v, ∀ x ∈ T, ¬d.G.Adj t x)

theorem clean_label (m : l ∈ misses d N) (x) (safe : x ∉ exceptions d p.q y {v}) :
    x ∉ exceptional d p.q y l := avoids safe m.1 ⟨v,mem_singleton_self _,s.exception m⟩

include test vld room sample dis off


theorem full_test (sub : K ⊆ T) (con : Joined d.G (insert v K))
    (full : ∀ i ∈ d.A, ∃ x ∈ N ∪ K, d.G.Adj x i) :
    excess p d N I < (∑ t ∈ K, rounded p d t) -
      (1+(p.L-1)) * alpha d.G (rounded p d) (away d.G v K) := by
  have best := (maximum_exists d.G (rounded p d) (away d.G v K)).choose_spec
  let A := (maximum_exists d.G (rounded p d) (away d.G v K)).choose
  have a (x) (m : x ∈ A) : x ∈ K ∧ ¬d.G.Adj v x := by
    simpa [away] using best.1 m
  have ak : A ⊆ K := fun _ m => (a _ m).1
  have ks := s.connected.common con s.at_end (mem_insert_self _ _)
  rw [union_insert,insert_eq_of_mem (mem_union_left _ s.at_end)] at ks
  have isub := s.first.trans (erase_subset _ _)
  have ind : d.G.IsIndepSet ↑(I ∪ A) := by
    apply independent_across s.ind best.2.1
    intro t b x h e
    exact off t (mem_erase.mpr ⟨fun eq => (a x h).2 (eq ▸ e),b⟩) x (sub (ak h)) e
  have h := test.full_factor vld room (sample.mono (union_subset_union Subset.rfl sub))
    ks full (union_subset_union isub ak) ind
  have d' := dis.mono_right sub
  rw [sum_union (d'.mono isub ak),sum_union d'] at h
  change _ < _ - _ * ∑ x ∈ A, rounded p d x
  unfold excess
  linarith only [h]

include clean in
theorem growth_test
    (sub : K ⊆ T) (con : Joined d.G (insert v K))
    (m : l ∈ misses d N) (actual : ∃ t ∈ K, d.G.Adj t l)
    (yk : Y ⊆ K) (ind : d.G.IsIndepSet ↑Y) (silent : ∀ t ∈ Y, ¬d.G.Adj t l) :
    (1+(p.L-1))*(∑ x ∈ Y, rounded p d x) - (∑ x ∈ K, rounded p d x) < l₀ := by
  have is := s.first.trans (erase_subset _ _)
  have a := s.first s.atV
  have ks := s.del.common con a (mem_insert_self _ _)
  rw [union_insert,insert_eq_of_mem (mem_union_left _ a)] at ks
  have subs := union_subset_union (erase_subset j N) sub
  have fixed := (erase_subset v _).trans s.first
  have both := union_subset_union fixed yk
  have all : Supports p d y (N.erase j ∪ K) (I.erase v ∪ Y) {l} := by
    obtain ⟨x,h,e⟩ := actual
    refine Or.inr ⟨l,m.1,rfl,⟨x,mem_union_right _ h,e⟩,?_,?_⟩
    · intro u k
      exact (mem_union.mp k).elim (fun b => m.2 _ (is (mem_erase.mp b).2)) (silent _)
    intro u k e
    rcases mem_union.mp k with h|h
    · have bound := sample.separate I (is.trans subset_union_left) s.ind _ m.1
      exact (mem_erase.mp h).1 (card_le_one.mp bound _ (mem_inter.mpr ⟨(mem_erase.mp h).2,e⟩)
        _ (mem_inter.mpr ⟨s.atV,s.exception m⟩))
    exact s.clean_label m _ (clean _ (sub (yk h))) e
  have ix := independent_across (s.ind.mono (show (↑(I.erase v) : Set ℕ) ⊆ ↑I from erase_subset _ _))
    ind (fun _ h _ b => off _ h _ (sub (yk b)))
  have bd := all.bound test vld room (subs.trans sample.sub) ks both ix
    (Or.inl (sample.mono (both.trans subs)))
  have ds := dis.mono (erase_subset j _) sub
  rw [sum_union (ds.mono fixed yk),sum_union ds] at bd
  have eq := s.fixed
  unfold excess at eq
  linarith only [bd,eq]

include inside in
theorem small_test (sub : Z ⊆ T) (touch : ∀ t ∈ Z, d.G.Adj v t)
    (ind : d.G.IsIndepSet ↑Z) (size : Z.card ≤ ⌈1+1/((p.L-1)-1)⌉₊)
    (m : l ∈ misses d N) (silent : ∀ t ∈ Z, ¬L l t) :
    (p.L-1)*(∑ x ∈ Z, rounded p d x) < l₀ := by
  have fixed := (erase_subset v _).trans s.first
  have is := s.first.trans (erase_subset _ _)
  have a := s.first s.atV
  have ks := s.del.attach_many a touch
  have subs := union_subset_union (erase_subset j N) sub
  have both := union_subset_union fixed (Subset.refl Z)
  have into := union_subset s.sub (sub.trans inside)
  have bound := (card_union_le N Z).trans ((Nat.add_le_add_left size _).trans s.small)
  obtain ⟨lab,eq⟩ := s.patterns.copy _ into bound l m.1
  have safe (u) (h : u ∈ N ∪ Z) := s.avoid lab.val lab.property u (into h)
  have active := s.patterns.active lab.property
  have actual := s.rules.actual _ (s.sub s.at_end) lab.val
    ((eq _ (mem_union_left _ s.at_end)).mpr (s.priv _ m).1) (safe _ (mem_union_left _ s.at_end))
  have part := (erase_subset j N).trans (show N ⊆ N ∪ Z from subset_union_left)
  have pre := both.trans (union_subset part subset_union_right)
  have all : Supports p d y (N.erase j ∪ Z) (I.erase v ∪ Z) {lab.val} := by
    refine Or.inr ⟨lab.val,active,rfl,⟨_,mem_union_left _ a,actual⟩,?_,fun _ b => safe _ (pre b)⟩
    intro t h e
    have see := (eq _ (pre h)).mp (s.rules.sees _ (into (pre h)) _ active e)
    rcases mem_union.mp h with b|b
    · exact (mem_erase.mp b).1 ((s.priv l m).2 _ (is (mem_erase.mp b).2) see)
    exact silent _ b see
  have ix := independent_across (s.ind.mono (show (↑(I.erase v) : Set ℕ) ⊆ ↑I from erase_subset _ _))
    ind (fun _ h _ b => off _ h _ (sub b))
  have bd := all.bound test vld room (subs.trans sample.sub) ks both ix
    (Or.inl (sample.mono (both.trans subs)))
  have ds := dis.mono (erase_subset j _) sub
  rw [sum_union (ds.mono_left fixed),sum_union ds] at bd
  have fixedGain := s.fixed
  unfold excess at fixedGain
  linarith only [bd,fixedGain]

include inside clean in
theorem repaired (con : Joined d.G (insert v T))
    (cover : Path.Meets L (misses d N) T) :
    ∃ x ∈ T, d.G.Adj v x ∧ ∀ i ∈ misses d N, L i x := by
  let A := misses d N
  have safe (l) (m : l ∈ A) (x) (a : x ∈ T) := s.clean_label m x (clean x a)
  have labels : A ⊆ ↑d.A := fun _ m => m.1
  have gr := test.representatives vld room (sample.mono subset_union_right) s.rate labels safe
    (L:=L) (fun l m x a => ⟨fun h => s.rules.actual x (inside a) l h (safe l m x a),
      s.rules.sees x (inside a) l (labels m)⟩)
  have viable : Path.Meets (restricted L A) Set.univ T :=
    fun i _ => cover i.val i.property
  have out := disjoint_left.mp dis s.at_end
  have result : ∃ x ∈ T, d.G.Adj v x ∧ ∀ i ∈ (Set.univ : Set A), restricted L A i x := by
    apply gr.repair out s.pos.le s.gain _ _ ⟨_,Subset.rfl,viable,con⟩
    · intro K sub full join
      have all (l) (m : l ∈ d.A) : ∃ x ∈ N ∪ K, d.G.Adj x l := by
        by_cases see : ∃ x ∈ N, d.G.Adj x l
        · obtain ⟨u,h,e⟩ := see
          exact ⟨u,mem_union_left _ h,e⟩
        push Not at see
        have k : l ∈ A := ⟨m,see⟩
        obtain ⟨u,b,e⟩ := full ⟨l,k⟩ (Set.mem_univ _)
        exact ⟨u,mem_union_right _ b,s.rules.actual _ (inside (sub b)) _ e (safe l k u (sub b))⟩
      refine ⟨s.full_test test vld room sample dis off sub join all,?_⟩
      intro Y a ind no
      unfold Path.Meets at no
      push Not at no
      obtain ⟨l,_,n⟩ := no
      obtain ⟨x,b,e⟩ := full l (Set.mem_univ _)
      exact s.growth_test test vld room sample dis clean off sub join l.property
        ⟨_,b,s.rules.actual _ (inside (sub b)) _ e (safe _ l.property x (sub b))⟩ a ind
        (fun _ h e => n _ h (s.rules.sees _ (inside (sub (a h))) _ (labels l.property) e))
    intro Z a edges ind _ size no
    unfold Path.Meets at no
    push Not at no
    obtain ⟨l,_,n⟩ := no
    exact s.small_test test vld room sample dis inside off a edges ind size l.property n
  obtain ⟨x,b,e,all⟩ := result
  exact ⟨x,b,e,fun l m => all ⟨l,m⟩ (Set.mem_univ _)⟩
end NewEnd
end
end AHC.State.Sample
