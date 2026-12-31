import AsymptoticHadwiger.RouteFull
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

variable {X Y' : Names} {h₀ : ℕ}

namespace RouteData
variable (s : RouteData p d y L C P W J' f n x v i j)
include s

theorem route_second (path : FirstPath d p.q y L P f n (rounded p d) (p.L-1))
    (test : TestBounds p y z) (vld : Extremal p F U d) (room : Room p)
    (prof : ProfileRules p d y C L) (pat : Patterns d L C J' k) (size : P.card + 1 ≤ k)
    (mn : MinimumFor d.G L (↑d.A) P v)
    (g : Growth d.G (insert x P ∪ insert v W) (rounded p d)
      (restricted L (insert i J')) (p.L-1))
    (one : ∃ a ∈ insert i J', PrivateAt L P (f n) a ∧ ∀ u ∈ insert v W, ¬L a u) :
    ∃ a, PrivateAt L P (f n) a ∧ ¬L a x ∧ ¬L a v := by
  by_contra! all
  have cover (a) (h : PrivateAt L P (f n) a) : L a x ∨ L a v :=
    or_iff_not_imp_left.mpr (all a h)
  obtain ⟨ends,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  have a := ends.left.1
  have b := ends.right.1
  have pc : insert x P ⊆ C := subset_union_left.trans s.sub
  obtain ⟨l,priv,np⟩ := s.partialEnd
  have bx := mem_insert_of_mem (b:=x) b
  obtain ⟨q,eq⟩ := pat.copy _ pc ((card_insert_le _ _).trans size) l
    (prof.active _ (pc bx) _ priv.1)
  let J := insert i J'
  let q' : J := ⟨q.val,Set.mem_insert_of_mem i q.property⟩
  have pr : PrivateAt (restricted L J) P (f n) q' :=
    ⟨(eq _ bx).mpr priv.1,fun t u h => priv.2 _ u ((eq _ (mem_insert_of_mem u)).mp h)⟩
  have nq : ¬restricted L J q' x := fun h => np ((eq _ (mem_insert_self _ _)).mp h)
  have qv : restricted L J q' v := all q.val pr nq
  have av := mem_union_left (insert v W) (show f 0 ∈ insert x P from mem_insert_of_mem a)
  have vv := mem_union_right (insert x P) (mem_insert_self v W)
  have inc (t) (h : L t (f 0)) : L t v := by
    have sub : insert v P ⊆ C := insert_subset (s.sub vv) ((subset_insert x P).trans pc)
    obtain ⟨k,e⟩ := pat.copy _ sub ((card_insert_le _ _).trans size) t (prof.active _ (s.sub av) _ h)
    let k' : J := ⟨k.val,Set.mem_insert_of_mem i k.property⟩
    have start : restricted L J k' (f 0) := (e _ (mem_insert_of_mem a)).mpr h
    apply (e v (mem_insert_self _ _)).mp
    by_contra no
    exact g.different_profiles av vv start no qv (fun h => ends.diff (pr.2 _ a h)) s.av
  have sides := parity_sides path.line path.eq
  have even : n%2 = 0 := even_length (path.line.number path.growth path.len path.left path.right).toHyp
  have ae : f 0 ∈ parity f n 0 := in_parity.mpr ⟨0,Nat.zero_le _,rfl,rfl⟩
  have be : f n ∈ parity f n 0 := in_parity.mpr ⟨n,le_rfl,even,rfl⟩
  have first := ends.route_even g s.out s.dis s.attach s.av be sides.even sides.cover
    sides.disjoint pr nq qv
  obtain ⟨X,Y,sub,xy,vx,xi,yi,con,del⟩ := s.sides path g one
  have yw : Y ⊆ W := fun t m => (mem_insert.mp (sub (mem_union_right _ m))).resolve_left
    (fun e => disjoint_left.mp xy vx (e ▸ m))
  have h := g.restrict (union_subset_union (subset_insert x P) sub)
  have ip : PrivateAt (restricted L J) P (f n) (⟨i,Set.mem_insert i J'⟩ : J) := s.priv
  have second := ends.route_odd h (s.dis.mono (subset_insert _ _) sub) xy vx del sides.cover
    sides.disjoint ae be sides.odd yi
    (fun u m t l => s.off u (mem_insert_of_mem (path.odd_inside.1 m)) t (yw l))
    ip (fun u m => s.miss _ (yw m))
  have third := s.full_bound path test vld room prof mn inc cover sub xy vx xi con
  apply route_sum g.factor _ first second third
  have pos (T) (m : T ⊆ insert x P ∪ insert v W) : 0 ≤ ∑ u ∈ T, rounded p d u :=
    sum_nonneg fun _ a => (g.positive _ (m a)).le
  have pp : P ⊆ insert x P ∪ insert v W := (subset_insert _ _).trans subset_union_left
  have es : parity f n 0 ⊆ P := sides.cover ▸ subset_union_left
  have os : parity f n 1 ⊆ P := sides.cover ▸ subset_union_right
  have ts := sub.trans (show insert v W ⊆ insert x P ∪ insert v W from subset_union_right)
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (pos _ (es.trans pp))
    (pos _ (os.trans pp))) (g.positive _ (mem_union_left _ (mem_insert_self _ _))).le)
    (pos _ (subset_union_left.trans ts))) (pos _ (subset_union_right.trans ts))
end RouteData
end
end AHC.State.Sample
