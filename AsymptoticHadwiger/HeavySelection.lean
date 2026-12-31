import AsymptoticHadwiger.PieceSelection
import AsymptoticHadwiger.HeavyPieces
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


def high (w : ℕ → ℝ) (h : ℝ) (W : Names) := W.filter fun x => h ≤ w x

def goalsAt (G : SimpleGraph ℕ) (v : ℕ) (w : ℕ → ℝ) (h : ℝ) (Z W : Names) :
    Finset Names := {hood G W v \ Z, high w h W \ Z}

theorem SamplingSpace.select_high (space : SamplingSpace p U z) (vld : Extremal p F U d)
    (init : v ∈ d.O) (lab : i ∈ d.A) (count : (D.card:ℝ) ≤ z^2)
    (reg : ∀ W ∈ D, Region d W (z^945))
    (adj : ∀ W ∈ D, z^945 ≤ (hood d.G W v).card)
    (many : ∀ W ∈ D, z^945 ≤ (high w h W).card) :
    let Z := exceptional d p.q (z^120) i
    Joint d p.q (z^120) D (fun W => W \ Z) (goalsAt d.G v w h Z) {v} (4*z^80) := by
  intro Z
  have nz : 0 < z := by linarith only [space.large]
  have loss : z^940 + (Z.card:ℝ) ≤ z^945 := by
    have t : (Z.card:ℝ) ≤ z^120 * (p.R * p.ρ) := exceptional_card vld (by positivity) lab
    have r := space.rank
    have a := space.rho
    have b := space.nonneg
    have l : z^120 * (p.R * p.ρ) ≤ z^120 * (z*z) := by gcongr
    rw [show z^120 * (z*z) = z^122 by ring] at l
    linarith only [t,l,pow_le_pow_right₀ (by linarith only [space.large] : 1 ≤ z)
      (by decide : 122 ≤ 940),power_gap space.large (by decide : 940 < 945)
      (by norm_num : (2:ℝ) ≤ 3000)]
  have few : (2:ℝ)^({v} : Names).card ≤ z := by
    rw [card_singleton,pow_one]
    linarith only [space.large]
  apply sample_many space.large vld space.nonneg space.rho space.rank space.order
    (sampled_single _ _ init) few count
  · exact fun W m => (reg W m).delete (by positivity) loss
  · intro W m T t
    have aux (I : Names) (s : I ⊆ W) (u : z^945 ≤ I.card) :
        I \ Z ⊆ W \ Z ∧ z^940 ≤ (I \ Z).card := by
      refine ⟨fun _ m => mem_sdiff.mpr ⟨s (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩,?_⟩
      linarith only [loss,u,after_delete I Z]
    rcases mem_insert.mp t with rfl|e
    · exact aux _ (filter_subset _ _) (adj W m)
    rw [mem_singleton.mp e]
    exact aux _ (filter_subset _ _) (many W m)
  intro W _
  have b : (goalsAt d.G v w h Z W).card ≤ 2 := by
    unfold goalsAt
    exact (card_insert_le _ _).trans (by simp)
  exact (Nat.cast_le.mpr b).trans (by
    norm_num
    linarith only [space.large,power_large space.large (by decide : 0 < 2000)])

theorem Meets.at_high (r : Meets d (W \ Z) (goalsAt d.G v w h Z W) S) :
    (∃ x ∈ S, d.G.Adj v x) ∧ ∃ x ∈ S, h ≤ w x := by
  obtain ⟨x,m⟩ := r.hit _ (mem_insert_self _ _)
  obtain ⟨u,t⟩ := mem_inter.mp m
  obtain ⟨y,a⟩ := r.hit _ (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨j,k⟩ := mem_inter.mp a
  exact ⟨⟨x,t,(mem_filter.mp (mem_sdiff.mp u).1).2⟩,y,k,(mem_filter.mp (mem_sdiff.mp j).1).2⟩

def Separated (G : SimpleGraph ℕ) (D : Finset Names) :=
  ∀ W ∈ D, ∀ T ∈ D, W ≠ T → ∀ x ∈ W, ∀ y ∈ T, x ≠ y ∧ ¬G.Adj x y

theorem TestBounds.count_high (test : TestBounds p y z) (vld : Extremal p F U d)
    (room : Room p) (rate : p.L - 1 = 1 + δ) (pos : 0 < δ)
    (lab : i ∈ d.A) (see : d.G.Adj v i)
    (miss : ∀ W ∈ D, ∀ x ∈ W, ¬d.G.Adj x i)
    (apart : Separated d.G D)
    (joint : Joint d p.q y D (fun W => W \ exceptional d p.q y i)
      (goalsAt d.G v (rounded p d) (δ*rounded p d v/3) (exceptional d p.q y i)) {v} g) :
    D.card < ⌈7/δ^2⌉₊ := by
  obtain ⟨T,s,_,meets⟩ := joint
  choose! A inside hits _ using meets
  have sub (W) (m : W ∈ D) : A W ⊆ W := (hits W m).sub.trans sdiff_subset
  have inj : Set.InjOn A ↑D := by
    intro W m Q n e
    by_contra ne
    obtain ⟨x,u,_⟩ := (hits W m).at_high.1
    exact (apart W m Q n ne x (sub W m u) x (sub Q n (e ▸ u))).1 rfl
  let B := insert v ((D.image A).biUnion id)
  have sampled : Sampled d p.q y B := by
    apply s.mono
    intro x h
    rcases mem_insert.mp h with rfl|a
    · exact mem_union_left _ (mem_singleton_self _)
    obtain ⟨I,u,k⟩ := mem_biUnion.mp a
    obtain ⟨W,m,rfl⟩ := mem_image.mp u
    exact mem_union_right _ (inside W m k)
  have safe : ∀ j ∈ ({i} : Set ℕ), ∀ x ∈ B, x ∉ exceptional d p.q y j := by
    rintro j (rfl : j = i) x u a
    rcases mem_insert.mp u with rfl|h
    · exact (mem_filter.mp a).2.1 see
    obtain ⟨I,w,k⟩ := mem_biUnion.mp h
    obtain ⟨W,m,rfl⟩ := mem_image.mp w
    exact (mem_sdiff.mp ((hits W m).sub k)).2 a
  have gr := test.actual vld room sampled (by linarith only [pos,rate]) {i}
    (Set.singleton_subset_iff.mpr lab) safe
  rw [rate] at gr
  rw [← card_image_of_injOn inj]
  apply gr.few_heavy (show v ∈ B from mem_insert_self _ _)
    (i := (⟨i,rfl⟩ : ({i} : Set ℕ))) see
  · intro I m
    have u : I ⊆ B := fun x a => mem_insert_of_mem (mem_biUnion.mpr ⟨I,m,a⟩)
    obtain ⟨W,h,rfl⟩ := mem_image.mp m
    exact ⟨u,(hits W h).joined,(hits W h).at_high⟩
  · intro I m x a
    obtain ⟨W,h,rfl⟩ := mem_image.mp m
    exact miss W h x (sub W h a)
  intro I m K n ne x a u b
  obtain ⟨W,h,rfl⟩ := mem_image.mp m
  obtain ⟨Q,l,rfl⟩ := mem_image.mp n
  exact apart W h Q l (fun e => ne (congrArg A e)) x (sub W h a) u (sub Q l b)

end
end AHC.State.Sample
