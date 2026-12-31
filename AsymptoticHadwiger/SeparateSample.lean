import AsymptoticHadwiger.CoverOne
import AsymptoticHadwiger.SampleLeg
import AsymptoticHadwiger.Retains

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}


theorem Joined.adjoin (t : Joined G T) (e : reaches G z T) :
    Joined G (insert z T) := by
  obtain ⟨v,m,f⟩ := e
  exact t.add m f.symm

theorem contact_insert : contact L (insert z S) i ↔ L i z ∨ contact L S i := by
  simp [contact]

/-- A connected sample avoiding the two private labels and introducing
a new label is anticomplete to the connected set. -/
theorem Growth.separate_sample (g : Growth G U w L r) (st : S ⊆ U) (tt : T ⊆ U)
    (s : Joined G S) (t : Joined G T)
    (xt : x ∈ T) (yt : y ∈ T) (xy : x ≠ y)
    (hx : PrivateAt L T x h) (iy : PrivateAt L T y i)
    (hs : ¬contact L S h) (is' : ¬contact L S i)
    (js : contact L S j) (jt : ¬contact L T j) :
    ∀ v ∈ T, ¬reaches G v S := by
  rintro v m ⟨u,n,e⟩
  have mx : Marked L (T ∪ S) x :=
    ⟨h,hx.1,fun w k l => hx.2 _ ((mem_union.mp k).resolve_right
      (fun a => hs ⟨_,a,l⟩)) l⟩
  have my : Marked L (T ∪ S) y :=
    ⟨i,iy.1,fun w k l => iy.2 _ ((mem_union.mp k).resolve_right
      (fun a => is' ⟨_,a,l⟩)) l⟩
  have seen : Meets L {j} (T ∪ S) := by
    rintro a k
    obtain rfl := Set.mem_singleton_iff.mp k
    obtain ⟨w,o,q⟩ := js
    exact ⟨_,mem_union_right _ o,q⟩
  exact jt ((g.restrict (union_subset tt st)).retains (t.union_edge s m n e)
    xt yt xy mx my subset_union_left t seen _ (Set.mem_singleton j))

theorem Growth.exclusive (g : Growth G U w L r) (st : S ⊆ U) (tt : T ⊆ U)
    (s : Joined G S) (t : Joined G T)
    (xu : x ∈ U) (yu : y ∈ U) (xt : reaches G x T) (yt : reaches G y T)
    (hx : L h x) (iy : L i y) (hy : ¬L h y) (ix : ¬L i x)
    (ht : ¬contact L T h) (it : ¬contact L T i)
    (hs : ¬contact L S h) (is' : ¬contact L S i)
    (js : contact L S j) (jt : ¬contact L T j) (jx : ¬L j x) (jy : ¬L j y) :
    ∀ v ∈ insert x (insert y T), ¬reaches G v S := by
  let B := insert x (insert y T)
  have e : reaches G x (insert y T) := by
    obtain ⟨v,m,a⟩ := xt
    exact ⟨v,mem_insert_of_mem m,a⟩
  have left : PrivateAt L B x h := by
    refine ⟨hx,fun v m k => (mem_insert.mp m).resolve_right ?_⟩
    intro f
    exact (mem_insert.mp f).elim (fun u => hy (u ▸ k)) (fun a => ht ⟨_,a,k⟩)
  have right : PrivateAt L B y i := by
    refine ⟨iy,fun v m k => ?_⟩
    have f := (mem_insert.mp m).resolve_left (fun u => ix (u ▸ k))
    exact (mem_insert.mp f).resolve_right (fun a => it ⟨_,a,k⟩)
  exact g.separate_sample st (insert_subset xu (insert_subset yu tt)) s
    ((t.adjoin yt).adjoin e) (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    (fun eq => hy (eq ▸ hx)) left right hs is' js (by
      simp only [contact_insert,not_or]; exact ⟨jx,jy,jt⟩)

end
end AHC.Path
