import AsymptoticHadwiger.PairExcess
namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k m n x v u i j h q l : ℕ}
  {L : ℕ → ℕ → Prop} {J : Set ℕ} {f g : ℕ → ℕ}

namespace PathPair
variable (a : PathPair p d y L P T W S f g n m x)
include a

theorem omegaPos : 0 < omegaVal p d f g n m := by
  have o := a.oddBound
  have b := a.bothGain
  rw [excess,a.without,sum_union (a.pw.mono_right (erase_subset _ _))] at b
  rw [excess,sum_union (a.pw.mono (erase_subset _ _) (erase_subset _ _)),
      sum_erase_eq_sub a.ap] at o
  exact pos_of_mul_pos_right (by linarith only [o,b] :
    0 < (p.L-1)*omegaVal p d f g n m) a.factor.le

theorem partialBound :
    (p.L-1)*(rounded p d (f 0) + rounded p d x) < rounded p d (f n) + diff p d f n := by
  have b := a.rightBound
  have h : x ∉ (parity f n 0).erase (f n) :=
    fun m => a.out (a.ep (mem_erase.mp m).2)
  have e := a.pwt
  unfold wt at e
  rw [excess,sum_insert h,sum_insert a.out,sum_erase_eq_sub a.eb,e] at b
  unfold diff internal wt
  linarith only [b]

theorem low (priv : PrivateAt L P (f n) i) (seen : L i x)
    (adj : d.G.Adj (f (n-1)) x) : (p.L-1)*mid p d f n < rounded p d x := by
  let U := (P.erase (f 0)).erase (f n)
  have s : U ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have o : parity f n 1 ⊆ U := fun _ t =>
    mem_erase.mpr ⟨(mem_erase.mp (a.path.odd_inside.1 t)).1,a.op t⟩
  have b := a.ends
  have c := (b.right.remove_other b.diff.symm b.other).delete (b.left.delete b.joined)
  have v : f (n-1) ∈ U :=
    mem_erase.mpr ⟨b.right.2.2.1.ne.symm,mem_erase.mpr ⟨b.other,b.right.2.1⟩⟩
  have h := a.negative (insert_subset a.xs (s.trans a.ps)) (c.add v adj)
    ⟨x,mem_insert_self _ _,seen⟩ (o.trans (subset_insert x _)) a.side.odd
    (fun y t l => (mem_erase.mp (o t)).1 (priv.2 y (s (o t)) l))
  rw [← a.oddGain]
  rw [excess,sum_insert (fun t => a.out (s t))] at h
  change excess p d U _ < _
  unfold excess
  linarith only [h]

end PathPair
end
end AHC.State.Sample
