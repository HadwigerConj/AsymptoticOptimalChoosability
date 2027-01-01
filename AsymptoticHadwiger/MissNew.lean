import AsymptoticHadwiger.WeightRates
import AsymptoticHadwiger.MovedMiss
import AsymptoticHadwiger.PieceSelection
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

open Filter

/-- Lemma 21. The two configurations, the candidate bound and the
partition properties are the inputs from Sections 9 and 10. -/
theorem miss_new_of_rates (hd : 0 < δ) (hs : δ ≤ 0.01) {ε : ℝ} {𝓕 : Filter ℕ} (rates₀ : WeightRates δ ε 𝓕) :
    ∀ᶠ t : ℕ in 𝓕, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    let a := (t:ℝ)^(0.945:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W S N : Names} {J' : Set ℕ} {f : ℕ → ℕ}
      {n i j u v : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ} {D : Finset Names},
    Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    ∀ (_ : MovedPath p d y δ L C P S N (f 0) v j J'),
    Substitute p d y L C S (f 0) v → rounded p d v ≤ rounded p d (f 0) →
    Sampled d p.q y (S ∪ N) → D.card ≤ ⌈1/p.β⌉₊ →
    (∀ B ∈ D, Region d B a) →
    (∀ B ∈ D, ∀ l ∈ d.A, (contact L B l).Nonempty → a ≤ (contact L B l).card) →
    (∀ B ∈ D, ∀ x ∈ B, Additional p d y C S x ∧ ¬Substitute p d y L C S (f 0) x ∧
      ∀ b ∈ S.erase (f 0), ¬d.G.Adj b x) →
    ∃ l ∈ misses d N, ∀ B ∈ D, a ≤ (hood d.G B v).card → ∀ x ∈ B, ¬L l x := by
  filter_upwards [rates₀.big,rates₀.twice,rates₀.room hd hs,
    route_of_rates hd hs rates₀] with t big few room rt
  intro ht p y a F U d vld small L C P W S N J' f n i j u v I₀ I₁ I₂ H₀ l₀ m₀ ω g D
    s mv member lighter initial number reg freq extra
  obtain ⟨nr,rho,rank,un,ln,sz⟩ := scale_budget hd hs ht big small
  have space : SamplingSpace p U (scale t) := ⟨big,nr,rho,rank,un⟩
  have ey : y = scale t^120 := by unfold y; rw [scale_pow ht]; norm_num
  have ea : a = scale t^945 := by unfold a; rw [scale_pow ht]; norm_num
  have test : TestBounds p y (scale t) := by rw [ey]; exact test_bounds hd ht big sz
  have app (k : ℕ) (h : RouteData p d y L C P W J' f n j v i k) :=
    (rt ht vld small s.setup h).2.2
  have info := s.info test vld (room ht) app member
  have len := (card_union_le S N).trans (Nat.add_le_add
    ((Nat.le_succ _).trans s.small) ((Nat.le_add_right _ _).trans mv.first.small))
  have mass := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) len).trans few
  have vo : ({v} : Names) ⊆ d.O :=
    singleton_subset_iff.mpr (initial.sub (mem_union_right _ mv.first.at_end))
  have loss := exceptions_bound big vld nr rho rank vo
    (by rw [card_singleton,Nat.cast_one]; linarith only [big])
  let R := D.filter fun B => a ≤ (hood d.G B v).card
  have count : (R.card:ℝ) ≤ scale t^2 :=
    (Nat.cast_le.mpr ((card_filter_le _ _).trans number)).trans ln
  have access (B) (m : B ∈ R) : Accessible d p.q y L {v} (S.erase (f 0)) B a := by
    obtain ⟨b,h⟩ := mem_filter.mp m
    refine ⟨reg B b,fun _ e _ k => (extra B b _ k).2.2 _ e,?_,freq B b,
      fun l _ x xB => s.setup.rules.actual x (extra B b x xB).1.inside l⟩
    refine h.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro x e
    exact mem_filter.mpr ⟨(mem_filter.mp e).1,v,mem_singleton_self _,(mem_filter.mp e).2⟩
  have joint : Joint d p.q y R (fun B => B \ exceptions d p.q y {v})
      (targets d L {v} (exceptions d p.q y {v})) (S ∪ N) (4*scale t^80) := by
    rw [ey] at initial ⊢
    rw [ey,ea] at access
    exact space.select vld initial mass access count loss
  obtain ⟨A,sampled,dis,get⟩ := joint
  have base : Joined d.G ({v} ∪ (∅ : Names)) := by rw [union_empty]; exact .single _
  obtain ⟨T,sub,con,src,hit⟩ := gather (D:=R) (L:=L) (Z:=exceptions d p.q y {v})
    (S:=A) base (fun B m => by obtain ⟨K,h,l,_⟩ := get B m; exact ⟨K,h,l⟩)
  rw [empty_union,singleton_union] at con
  obtain ⟨l,miss,no⟩ := s.moved_miss test vld (room ht) mv member info lighter
    (sampled.mono (union_subset_union Subset.rfl sub)) (dis.mono_right sub)
    (fun x h => by obtain ⟨_,_,e⟩ := src x h; exact (mem_sdiff.mp e).2)
    (fun x h => by
      obtain ⟨B,m,e⟩ := src x h
      exact extra B (mem_filter.mp m).1 x (mem_sdiff.mp e).1) con
  refine ⟨l,miss,?_⟩
  intro B b adj x m e
  obtain ⟨t,h,k⟩ := hit B (mem_filter.mpr ⟨b,adj⟩) l miss.1 ⟨x,mem_filter.mpr ⟨m,e⟩⟩
  exact no t h k

theorem miss_new (hd : 0 < δ) (hs : δ ≤ 0.01) :
    ∀ᶠ t : ℕ in atTop, ∀ ht : 1 < (t:ℝ),
    let p := paperParams δ hd t ht
    let y := (t:ℝ)^(0.12:ℝ)
    let a := (t:ℝ)^(0.945:ℝ)
    ∀ {F : SimpleGraph ℕ} {U : Names} {d : Data}, Extremal p F U d →
    (U.card:ℝ) ≤ 2*(t:ℝ)^(1+δ^2/100) →
    ∀ {L : ℕ → ℕ → Prop} {C P W S N : Names} {J' : Set ℕ} {f : ℕ → ℕ}
      {n i j u v : ℕ} {I₀ I₁ I₂ : Names} {H₀ l₀ m₀ ω g : ℝ} {D : Finset Names},
    Designations p d y δ L C P W S J' f n i j u I₀ I₁ I₂ H₀ l₀ m₀ ω g →
    ∀ (_ : MovedPath p d y δ L C P S N (f 0) v j J'),
    Substitute p d y L C S (f 0) v → rounded p d v ≤ rounded p d (f 0) →
    Sampled d p.q y (S ∪ N) → D.card ≤ ⌈1/p.β⌉₊ →
    (∀ B ∈ D, Region d B a) →
    (∀ B ∈ D, ∀ l ∈ d.A, (contact L B l).Nonempty → a ≤ (contact L B l).card) →
    (∀ B ∈ D, ∀ x ∈ B, Additional p d y C S x ∧ ¬Substitute p d y L C S (f 0) x ∧
      ∀ b ∈ S.erase (f 0), ¬d.G.Adj b x) →
    ∃ l ∈ misses d N, ∀ B ∈ D, a ≤ (hood d.G B v).card → ∀ x ∈ B, ¬L l x :=
  miss_new_of_rates hd hs (WeightRates.fixed hd (show (0:ℝ) < 1 by norm_num))
end
end AHC.State.Sample
