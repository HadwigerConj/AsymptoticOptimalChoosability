import AsymptoticHadwiger.CommonSecondVertex
import AsymptoticHadwiger.FewNew
import AsymptoticHadwiger.MissNew
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace ReturnCopy
open PathPair
variable {w : ℕ} {G cost : ℝ} {K : Set ℕ}
  (c : ReturnCopy p d z δ L C J G cost)

theorem heavy : ∀ t ∈ c.S, δ * rounded p d (c.f c.n) < rounded p d t := by
  intro t h
  have s := c.config
  have a := c.pair
  have path := s.setup.first
  rw [a.all] at h
  rcases mem_union.mp h with b|b
  · rcases mem_insert.mp b with rfl|m
    · exact s.partial_lower a.growth
    exact path.line.all_above path.eq path.len path.growth path.left path.right _ m
  rw [a.beyond] at b
  have m := (mem_erase.mp b).2
  rw [← a.eq] at m
  obtain ⟨j,u,rfl⟩ := mem_vertices.mp m
  have r := (a.line.number a.gr a.len a.mark a.right).above u
  change (p.L-1-1)*rounded p d (c.g 0) < rounded p d (c.g j) at r
  rw [s.setup.rate,a.start,show (1:ℝ)+δ-1=δ by ring] at r
  exact r

theorem candidate_height (r : c.Ready) (h : c.candidate v) (u : c.usable v w) :
    rounded p d (c.f c.n) / 2 < rounded p d v := by
  obtain ⟨_,_,_,ext⟩ := c.space.space
  have b := (r v h).1 w u
  have e := c.config.setup
  have sub := Relocation.inside c.pair b
  have sample := (Relocation.joint c.pair b).mono subset_union_right
  have gr := e.rules.effective_growth c.space.tests ext c.space.room
    (by linarith only [e.rate,e.pos]) sample sub e.pat e.safe
    ((Relocation.size c.pair).trans ((Nat.add_le_add_left (by decide : 2 ≤ 3) _).trans c.width))
  have path := Relocation.new_path c.pair b e.rules gr
  have back := path.reverse
  have t := (back.line.number back.growth back.len back.left back.right).tip
  change rounded p d (reversePath (swapStart c.f v w) c.n 0) < 2 * rounded p d (reversePath (swapStart c.f v w) c.n c.n) at t
  rw [reversePath,reversePath,Nat.sub_zero,Nat.sub_self,b.start.end_eq] at t
  exact (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_comm]; exact t)

end ReturnCopy
end
end AHC.State.Sample
