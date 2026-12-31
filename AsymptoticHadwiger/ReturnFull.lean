import AsymptoticHadwiger.RouteThird
import AsymptoticHadwiger.ReturnPath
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


def privateFamily (L : ℕ → ℕ → Prop) (P : Names) (u : ℕ) (J : Set ℕ) :=
  {j : J | PrivateAt L P u j.val}

theorem Patterns.covers_end (pat : Patterns d L C J' k)
    (pc : P ⊆ C) (tc : T ⊆ C) (size : P.card + T.card ≤ k)
    (cover : AHC.Path.Meets (restricted L (insert i J')) (privateFamily L P u (insert i J')) T)
    (lab : j ∈ d.A) (priv : PrivateAt L P u j) (m : u ∈ P) :
    ∃ v ∈ T, L j v := by
  obtain ⟨a,e⟩ := pat.copy _ (union_subset pc tc) ((card_union_le _ _).trans size) j lab
  have pr : PrivateAt L P u a.val := ⟨(e _ (mem_union_left _ m)).mpr priv.1,
    fun v k h => priv.2 v k ((e _ (mem_union_left _ k)).mp h)⟩
  obtain ⟨v,t,h⟩ := cover ⟨a.val,Set.mem_insert_of_mem i a.property⟩ pr
  exact ⟨v,t,(e _ (mem_union_right _ t)).mp h⟩

theorem FirstPath.return_full (path : FirstPath d p.q y L P f n (rounded p d) r)
    (prof : ProfileRules p d y C L) (pat : Patterns d L C J' k)
    (pc : P ⊆ C) (tc : T ⊆ C) (size : P.card + T.card ≤ k)
    (cover : AHC.Path.Meets (restricted L (insert i J'))
      (privateFamily L P (f n) (insert i J')) T)
    (vt : v ∈ T) (inc : ∀ j, L j (f 0) → L j v)
    (safe : ∀ u ∈ T, u ∉ exceptions d p.q y P) :
    ∀ j ∈ d.A, ∃ x ∈ P ∪ T, d.G.Adj x j := by
  intro j lab
  by_cases e : ∃ x ∈ P, d.G.Adj x j
  · obtain ⟨x,u,h⟩ := e
    exact ⟨x,mem_union_left _ u,h⟩
  push Not at e
  obtain ⟨u,m,h,l⟩ := path.private_miss (i:=j) ⟨lab,e⟩
  have up : u ∈ P := by
    rcases mem_insert.mp m with rfl|a
    · exact path.line.inside _ (Nat.zero_le _)
    rw [mem_singleton.mp a]
    exact path.line.inside _ le_rfl
  have bad : u ∈ exceptional d p.q y j :=
    by_contra fun k => e u up (path.actual j lab u up h k)
  have seen : ∃ x ∈ T, L j x := by
    rcases mem_insert.mp m with rfl|a
    · exact ⟨v,vt,inc j h⟩
    obtain rfl := mem_singleton.mp a
    exact pat.covers_end pc tc size cover lab ⟨h,l⟩ up
  obtain ⟨x,t,b⟩ := seen
  exact ⟨x,mem_union_right _ t,prof.actual _ (tc t) _ b (avoids (safe x t) lab ⟨u,up,bad⟩)⟩

theorem FirstPath.no_even_contact (path : FirstPath d q y L P f n w r)
    (mn : MinimumFor d.G L (↑d.A) P v) (inc : ∀ j, L j (f 0) → L j v) :
    ∀ u ∈ (parity f n 0).erase (f 0), ¬d.G.Adj u v := by
  obtain ⟨_,a,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
  intro u m e
  obtain ⟨ne,p⟩ := mem_erase.mp m
  obtain ⟨i,t,b,rfl⟩ := in_parity.mp p
  have diff : f i ≠ f 1 := by
    intro eq
    have := path.line.inj i t 1 path.len eq
    omega
  obtain ⟨j,_,q,miss⟩ := a.short_miss mn
    ⟨_,mem_erase.mpr ⟨diff,mem_erase.mpr ⟨ne,path.line.inside _ t⟩⟩,e⟩
  exact miss (inc j q.1)
end
end AHC.State.Sample
