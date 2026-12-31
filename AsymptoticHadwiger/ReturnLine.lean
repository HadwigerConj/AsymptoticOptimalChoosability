import AsymptoticHadwiger.EvenGain
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}
variable {O Z H Y M N : Names} {D E : Finset Names} {a cost : ℝ}
variable {pieces : Finset Names} {R : Names} {V : Names → Names} {g : Names → ℕ}

variable {l : ℕ}
variable {g' : ℕ → ℕ} {m : ℕ}

/-- T is the path Q, with its first vertex still included. -/
structure ReturnLine (p : Params) (d : Data) (L : ℕ → ℕ → Prop)
    (J : Set ℕ) (W T : Names) (b u i : ℕ) (g : ℕ → ℕ) (m : ℕ) : Prop where
  path : Line d.G T g m
  eq : vertices g m = T
  len : 0 < m
  first : g 0 = b
  last : g m = u
  sub : T ⊆ insert b (insert u W)
  gr : Growth d.G T (rounded p d) (restricted L (insert i J)) (p.L-1)
  left : Marked (restricted L (insert i J)) T (g 0)
  right : Marked (restricted L (insert i J)) T (g m)

theorem ContactData.return_line (a : ContactData p d z δ L C P W J k f n x i h q u l)
    (s : EndSpace p d z δ L C P J k f n) :
    ∃ T g m, ReturnLine p d L J W T (f n) u i g m := by
  obtain ⟨T,g,m,line,eq,len,b,y,sub,r,h,t⟩ := a.line s
  exact ⟨T,g,m,line,eq,len,b,y,sub,r,h,t⟩

namespace ReturnLine
variable (r : ReturnLine p d L J W T b u i g' m)
include r

theorem start : b ∈ T := r.first ▸ r.path.inside 0 (Nat.zero_le _)
theorem finish : u ∈ T := r.last ▸ r.path.inside _ le_rfl

theorem beyond : T.erase b ⊆ insert u W :=
  fun _ m => (mem_insert.mp (r.sub (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1

theorem small (rate : p.L-1 = 1+δ) (hd : 0 < δ) (hs : δ ≤ 1/100) :
    T.card ≤ ⌈6/δ⌉₊ := by
  have b := (r.path.number r.gr r.len r.left r.right).length_bound
  change (m:ℝ)+1 < (1+(p.L-1))/((p.L-1)-1) at b
  rw [rate,show (1:ℝ)+δ-1 = δ by ring,lt_div_iff₀ hd] at b
  have sz : T.card ≤ m+1 := by
    rw [← r.eq,vertices]
    exact card_image_le.trans (le_of_eq (card_range _))
  refine sz.trans (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil (6/δ))))
  push_cast
  rw [le_div_iff₀ hd]
  linarith only [b,hs]

end ReturnLine

end
end AHC.State.Sample
