import AsymptoticHadwiger.Retains
import AsymptoticHadwiger.RouteLabels
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {D' : Finset (Finset ℕ)} {i : ι} {h δ : ℝ}

variable {j : ι} {f : ℕ → ℕ} {n : ℕ}

/-- The length-three path z,y,x,b with private ends must have a chord. -/
theorem Growth.four_chord (g : Growth G U w hit r)
    (zU : z ∈ U) (yU : y ∈ U) (xU : x ∈ U) (bU : b ∈ U)
    (zy : G.Adj z y) (yx : G.Adj y x) (xb : G.Adj x b)
    (zx : ¬G.Adj z x) (zs : hit i z) (yn : ¬hit i y) (xn : ¬hit i x) (bn : ¬hit i b)
    (bs : hit j b) (zm : ¬hit j z) (ym : ¬hit j y) (xm : ¬hit j x) : G.Adj y b := by
  by_contra yb
  let T : Finset ℕ := {z,y,x,b}
  have sub : T ⊆ U := insert_subset zU (insert_subset yU
    (insert_subset xU (singleton_subset_iff.mpr bU)))
  have con : Joined G T :=
    (((Joined.single b).add (mem_singleton_self _) xb.symm).add (mem_insert_self _ _)
      yx.symm).add (mem_insert_self _ _) zy.symm
  have mz : Marked hit T z := by
    refine ⟨i,zs,?_⟩
    simp [T,yn,xn,bn]
  have mb : Marked hit T b := by
    refine ⟨j,bs,?_⟩
    simp [T,zm,ym,xm]
  have bz : b ≠ z := fun e => zm (e ▸ bs)
  let c (t : ℕ) : Bool := decide (t = z ∨ t = x)
  have col : Proper G T c := by
    have xz' : ¬G.Adj x z := fun e => zx e.symm
    have by'' : ¬G.Adj b y := fun e => yb e.symm
    simp [Proper,T,c,zy.ne.symm,yx.ne,bz,xb.ne.symm,zx,xz',yb,by'']
  have eq := (g.restrict sub).same Subset.rfl con col (show z ∈ T by simp [T])
    (show b ∈ T by simp [T]) mz mb
  simp [c,bz,xb.ne.symm] at eq

theorem Line.suffix (l : Line G D f n) (eq : vertices f n = D) (len : 0 < n)
    (g : Growth G D w hit r) (left : Marked hit D (f 0)) (right : Marked hit D (f n))
    (hn : 3 ≤ n) :
    ∃ S ⊆ D.erase (f 0), f n ∈ S ∧ Joined G S ∧ S.card + 2 < D.card ∧
      ∀ k, 3 ≤ k → k ≤ n → f k ∈ S := by
  let S := (Ico 3 (n+1)).image f
  have mem (k) (a : 3 ≤ k) (b : k ≤ n) : f k ∈ S :=
    mem_image_of_mem _ (mem_Ico.mpr ⟨a,Nat.lt_succ_of_le b⟩)
  have join : Joined (G.comap f) (Ico 3 (n+1)) :=
    (l.number g len left right).join_interval 3 n le_rfl hn
  refine ⟨S,?_,mem n hn le_rfl,join.image,?_,mem⟩
  · intro v m
    obtain ⟨k,a,rfl⟩ := mem_image.mp m
    obtain ⟨t,b⟩ := mem_Ico.mp a
    have e := Nat.le_of_lt_succ b
    exact mem_erase.mpr ⟨fun h => (show k ≠ 0 by omega)
      (l.inj k e 0 (Nat.zero_le _) h),l.inside k e⟩
  have inj : Set.InjOn f ↑(range (n+1)) :=
    fun i a j b => l.inj i (Nat.le_of_lt_succ (mem_range.mp a)) j
      (Nat.le_of_lt_succ (mem_range.mp b))
  rw [← eq,vertices,card_image_of_injOn inj,card_range]
  have sm : S.card ≤ (Ico 3 (n+1)).card := card_image_le
  rw [Nat.card_Ico] at sm
  omega
end
end AHC.Path
