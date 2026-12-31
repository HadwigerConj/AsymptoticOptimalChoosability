import AsymptoticHadwiger.GroupSelection
namespace AHC.Earlier
open Finset AHC.State AHC.State.Sample
noncomputable section
open scoped Classical


variable {p : Plan} {d : Stage} {I J : Names} {a b : ℕ} {F : Finset (Roots p.S p.t)}

variable {Q : ℕ → Bundle} {j : ↥p.S}


structure Run (p : Plan) where
  stage : Stage
  groups : ℕ → Bundle
  level : Roots p.S p.t → ℝ

namespace Run
variable {z : Run p}

def gain (z : Run p) :=
  mass p z.stage.A z.groups - p.L * ∑ v, (z.level v - 1)

structure History (F : Finset (Roots p.S p.t)) (z : Run p) : Prop where
  family : Family p z.stage F z.groups
  pending : ∀ j ∈ F, z.level j = 1
  past : ∀ j ∉ F, p.cap z.stage.l ≤ z.level j
  created : ∀ j : ↥p.S, j.val ∈ z.stage.A → z.stage.stamp j.val = z.level (.inl j)
  count : z.stage.count + F.card ≤ p.t
  balance : (∑ v ∈ p.support, p.w v) ≤
    (∑ v ∈ z.stage.W, p.w v) + mass p z.stage.A z.groups + z.stage.loss

def Live (F : Finset (Roots p.S p.t)) (z : Run p) := z.stage.Valid p ∧ History F z

def start (p : Plan) : Run p := ⟨Stage.start p,fun _ => ⟨∅,∅⟩,fun _ => 1⟩

theorem initial (h : p.Sound) : Live univ (start p) ∧ gain (start p) = 0 := by
  have fam : Family p (Stage.start p) univ (start p).groups := by
    constructor <;> simp [Stage.start]
  refine ⟨⟨Stage.valid_start h,fam,fun _ _ => rfl,by simp,by simp [start,Stage.start],?_,?_⟩,?_⟩
  · simp only [start,Stage.start,card_univ,roots_card h.rootSize,zero_add,le_refl]
  · simp [start,Stage.start,mass]
  simp [gain,start,Stage.start,mass]

theorem History.drop (r : History F z) (v : ℕ) (m : v ∈ z.stage.W) :
    History F {z with stage := Stage.dropVertex p z.stage v} := by
  refine ⟨r.family.restrict rfl Subset.rfl (erase_subset _ _) ?_
    (fun a k => (r.family.valid a k).assigned),r.pending,r.past,r.created,r.count,?_⟩
  · intro a e x l
    have u := r.family.valid a e
    exact mem_erase.mpr ⟨fun eq => disjoint_left.mp u.free m (eq ▸ l),u.sub l⟩
  simp only [Stage.dropVertex]
  linarith only [r.balance,add_sum_erase z.stage.W p.w m]

theorem History.lower (h : p.Sound) (r : History F z) :
    History F {z with stage := Stage.decrease p z.stage} := by
  refine ⟨r.family.restrict rfl Subset.rfl Subset.rfl (fun a k => (r.family.valid a k).sub)
    (fun a k => (r.family.valid a k).assigned),r.pending,?_,r.created,r.count,r.balance⟩
  intro v off
  exact (Stage.next_cap p z.stage.l).trans_le ((sub_le_self _ h.positive.le).trans (r.past _ off))

theorem Live.prepare (h : p.Sound) (live : Live F z) :
    ∃ y, Live F y ∧ gain y = gain z ∧ Stage.Ready p y.stage := by
  let C (d : Stage) := History F {z with stage := d} ∧ gain {z with stage := d} = gain z
  obtain ⟨e,ok,⟨r,g⟩,ready⟩ := Stage.prepare (C:=C) h live.1 ⟨live.2,rfl⟩
    (fun _ _ c v m => ⟨c.1.drop v m,c.2⟩) (fun _ _ c _ => ⟨c.1.lower h,c.2⟩)
  exact ⟨{z with stage := e},⟨ok,r⟩,g,ready⟩
end Run
end
end AHC.Earlier
