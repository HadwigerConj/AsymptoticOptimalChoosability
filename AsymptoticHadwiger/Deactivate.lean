import AsymptoticHadwiger.DeleteBound
import AsymptoticHadwiger.GrowthParameters
namespace AHC.State
open Finset
noncomputable section
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}

variable {i : ℕ}

def neighbours (d : Data) (i : ℕ) : Names := by
  classical
  exact d.O.filter fun x => d.G.Adj x i

theorem mem_neighbours {x : ℕ} : x ∈ neighbours d i ↔ x ∈ d.O ∧ d.G.Adj x i := by
  classical
  exact mem_filter

def deactivate (d : Data) (i : ℕ) : Data :=
  {d with A := d.A.erase i, marks := d.marks ∪ (neighbours d i).image (fun x => (i,x))}

theorem Valid.deactivate (v : Valid p F U d) (hi : i ∈ d.A) :
    Valid p F U (State.deactivate d i) := by
  refine ⟨v.model,v.disj,(erase_subset i d.A).trans v.active,v.symm,v.actual,
    fun _ x _ y => v.clique _ (mem_erase.mp x).2 _ (mem_erase.mp y).2,
    v.sparse,?_,v.cert,v.images,v.nn,?_⟩
  · intro e he
    rcases mem_union.mp he with old|new
    · obtain ⟨l,a,n,m⟩ := v.marks _ old
      exact ⟨l,a,n,m.imp_right (fun h j => h (mem_erase.mp j).2)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp new
    obtain ⟨o,e⟩ := mem_neighbours.mp hx
    exact ⟨v.active hi,mem_union_left _ o,e.ne.symm,Or.inr (notMem_erase _ _)⟩
  · intro Q r
    apply v.dual
    refine ⟨r.sub,?_,r.label,fun _ m => r.mark _ (mem_union_left _ m),r.pass⟩
    intro x hx ox y hy ay e
    by_cases eq : y = i
    · subst y
      exact r.mark (i,x) (mem_union_right _ (mem_image_of_mem _
        (mem_neighbours.mpr ⟨ox,e⟩))) hy hx
    exact r.edge _ hx ox _ hy (mem_union.mpr ((mem_union.mp ay).imp_right
      (fun a => mem_erase.mpr ⟨eq,a⟩))) e

theorem Extremal.neighbour_bound (h : Extremal p F U d) (hi : i ∈ d.A) :
    p.τ ≤ p.ξ * (neighbours d i).card := by
  have b := h.maximum _ (h.toValid.deactivate hi)
  have m : ((deactivate d i).marks.card : ℝ) ≤ d.marks.card + ((neighbours d i).card:ℝ) := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have a : ((deactivate d i).A.card : ℝ) + 1 = d.A.card := by
    exact_mod_cast card_erase_add_one hi
  unfold score at b
  have eq : (deactivate d i).live = d.live := rfl
  rw [eq,show (deactivate d i).L = d.L from rfl,show (deactivate d i).O = d.O from rfl,
    show (deactivate d i).w = d.w from rfl,show (deactivate d i).E = d.E from rfl,
    show (deactivate d i).cert = d.cert from rfl] at b
  linarith only [b,mul_le_mul_of_nonneg_left m p.hx,congrArg (fun y : ℝ => p.τ*y) a]

open Real
variable {δ : ℝ} {hd : 0 < δ} {t : ℕ} {ht : 1 < (t:ℝ)}

theorem Extremal.marks_bound (h : Extremal (paperParams δ hd t ht) F U d)
    (hi : i ∈ d.live) : ((incident d i).card:ℝ) ≤ (t:ℝ)^(0.9999:ℝ) := by
  let p := paperParams δ hd t ht
  have tp : 0 < (t:ℝ) := by linarith
  have b : (t:ℝ)^(-0.9999:ℝ) * (incident d i).card ≤ 1 :=
    (le_add_of_nonneg_left p.hb.le).trans ((h.vertex_bound hi).trans (h.due_le hi))
  rw [rpow_neg tp.le,inv_mul_le_iff₀ (rpow_pos_of_pos tp _),mul_one] at b
  exact b

theorem Extremal.many_neighbours (h : Extremal (paperParams δ hd t ht) F U d)
    (hi : i ∈ d.A) : (t:ℝ)^(0.99985:ℝ) ≤ (neighbours d i).card := by
  have tp : 0 < (t:ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos tp (-0.9999))
  rw [← rpow_add tp]
  exact (rpow_le_rpow_of_exponent_le ht.le
    (by norm_num : (-0.9999:ℝ) + 0.99985 ≤ -0.00001)).trans (h.neighbour_bound hi)

end
end AHC.State
