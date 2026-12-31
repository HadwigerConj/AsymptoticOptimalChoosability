import AsymptoticHadwiger.SampleLeg
import AsymptoticHadwiger.ReturnPath
import AsymptoticHadwiger.PrivateLeaf

namespace AHC.Path
open Finset
noncomputable section
open scoped Classical
variable {ι : Type} {G : SimpleGraph ℕ} {U S T P Q : Finset ℕ}
  {x y z b : ℕ} {L : ι → ℕ → Prop} {h i j : ι}
  {w : ℕ → ℝ} {r : ℝ}

variable {a : ℕ}

/-- Private contact at b gives an upper bound on every independent
set in the leg. The return-path estimate at a gives the reverse bound. -/
theorem Leg.heavy (l : Leg G L h i z S P x) (g : Growth G U w L r)
    (ps : P ⊆ U) (au : a ∈ U) (bu : b ∈ U) (ap : a ∉ P) (bp : b ∉ P)
    (az : G.Adj z a) (bz : G.Adj z b) (apart : ∀ v ∈ P, G.Adj v a → v = z)
    (ma : Marked L (insert a P) z) (mb : Marked L (insert b P) b) :
    2*w a < w b := by
  have meet : Meets L {h,i} P := by
    intro j m
    rcases Set.mem_insert_iff.mp m with rfl|e
    · exact ⟨_,l.first,l.start⟩
    obtain rfl := Set.mem_singleton_iff.mp e
    exact ⟨_,l.last,l.label⟩
  obtain ⟨T,s,zt,con,all,_,choice⟩ := (g.restrict ps).return_path l.joined meet
    (Set.mem_insert h _) (show PrivateAt L P z h from ⟨l.start,l.only⟩)
  rcases choice with eq|⟨_,⟨c,col⟩,y,m,ne,my,del⟩
  · obtain ⟨v,m,e⟩ := all i (by simp)
    rw [eq,mem_singleton] at m
    exact (l.ends ((l.unique v (s (by rwa [eq,mem_singleton])) e).symm.trans m)).elim
  have aa := insert_subset_insert a s
  have bb := insert_subset_insert b s
  obtain ⟨E,e,ind,low⟩ := (g.restrict (aa.trans (insert_subset au ps))).return_gain
    (fun k => ap (s k)) az (fun v m => apart v (s m)) con col zt (ma.mono aa) m ne my del
  have high := (g.restrict (insert_subset bu ps)).half bb (con.add zt bz) mb
    (mem_insert_self _ _) (e.trans (subset_insert _ _)) ind (fun k => bp (s (e k)))
  rw [sum_insert (show b ∉ T from fun k => bp (s k))] at high
  linarith only [low,high]

end
end AHC.Path
