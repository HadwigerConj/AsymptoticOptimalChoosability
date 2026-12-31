import AsymptoticHadwiger.GroupSupply
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

variable {κ : ℕ → Names} {A D : Names} {t : ℕ}
namespace Classes
variable (a : Groups p d z δ C κ)
include a

theorem Groups.thick (big : 3000 ≤ z) (sub : A ⊆ C) (loss : ((C \ A).card:ℝ) ≤ z^621) :
    ReturnCopy.Thick d A κ z := by
  intro v m
  have vc := sub m
  have eq : ReturnCopy.group A κ v = κ v \ (C \ A) := by
    ext u
    constructor
    · intro h
      obtain ⟨ua,e⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨e ▸ a.own u (sub ua),fun b => (mem_sdiff.mp b).2 ua⟩
    intro h
    obtain ⟨b,k⟩ := mem_sdiff.mp h
    have data := a.part v vc u b
    exact mem_filter.mpr ⟨by_contra fun j => k (mem_sdiff.mpr ⟨data.1,j⟩),data.2.1⟩
  rw [eq]
  have one : 1 ≤ z := by linarith
  have pos : 0 < z := by linarith
  have reg := (a.reg v vc).delete (by positivity : 0 < z^950)
    (Z:=C \ A) (by
      linarith only [loss,pow_le_pow_right₀ one (by decide : 621 ≤ 950),
        power_gap big (by decide : 950 < 960) (by norm_num : (2:ℝ) ≤ 3000)])
  constructor
  · exact reg.robust (pow_lt_pow_right₀ (by linarith : 1 < z) (by decide))
  linarith only [after_delete (κ v) (C \ A),loss,a.size v vc,
    pow_le_pow_right₀ one (by decide : 621 ≤ 975),
    power_gap big (by decide : 975 < 980) (by norm_num : (4:ℝ) ≤ 3000)]

theorem Groups.index (few : (p.t:ℝ)^(8*(δ^2/25)) ≤ z) :
    Index p d z (classProfile d κ) C κ := by
  refine ⟨a.sub,a.count.trans few,?_⟩
  intro x m v b e
  have h : x ∈ κ v := e ▸ a.own x m
  exact ⟨(a.part _ b _ h).2.2,by simp only [classProfile,e,forall_const,iff_self]⟩

theorem Groups.rules (space : SamplingSpace p U z) (ext : Extremal p F U d)
    (test : TestBounds p (z^120) z) (room : Room p) :
    ProfileRules p d (z^120) C (classProfile d κ) := by
  have b := space.exception_bound.trans_lt
    (pow_lt_pow_right₀ (by linarith only [space.large] : 1 < z) (by decide : 122 < 960))
  exact test.class_rules ext room b a.own a.reg fun x m u n v j =>
    (a.part x m u n).2.2.trans (a.part x m v j).2.2.symm

end Classes
end
end AHC.State.Sample
