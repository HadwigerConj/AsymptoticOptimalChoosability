import AsymptoticHadwiger.LocalClusters

namespace AHC.Local
open Finset Coin
noncomputable section

variable {V : Type} {F : SimpleGraph V} {x y z v w u : V} {U W : Set V}
  {m n i j k l r s d t : ℕ} {o : V → ℕ}

variable [Fintype V]

/-- The minimum and maximum anchors of a ball determine an interval
of ranks. A separator of minimum layer in this interval covers the ball. -/
theorem capture (F : SimpleGraph V) (o : V → ℕ) (r : ℕ) (z : V) :
    ∃ k w, Covers F r (cluster F o r (k,w)) z := by
  let a := anchor F o r
  obtain ⟨x,mx,hx⟩ := exists_min_image _ a (ball_nonempty F r z)
  obtain ⟨y,my,hy⟩ := exists_max_image _ a (ball_nonempty F r z)
  have cx := mem_ball.mp mx
  have cy := mem_ball.mp my
  obtain ⟨k,l,b,hk⟩ := Layers.select (bag F o x) (hx y my)
  obtain ⟨u,m,hm,eq,p⟩ := anchor_hit F o r x
  obtain ⟨w,n,hn,low,high,q,_⟩ := p.stop eq.ge (eq.le.trans l)
  refine ⟨k,w,?_⟩
  intro v cv
  have mv := mem_ball.mpr cv
  have above : a y ≤ o v := anchor_le ((cy.symm.add cv).mono (by omega))
  have top : a y ≤ o x := anchor_le ((cy.symm.add cx).mono (by omega))
  obtain ⟨i,hi,g⟩ := across (o := o) cv cx cy
  have path : Steps F (rest o k) (i+n) v w := (g.mono (rest_sub b)).append q
  apply mem_cluster.mpr
  refine ⟨b.trans above,?_,i+n,by omega,path.mono (rest_sub high)⟩
  exact Layers.active_of_min l b hk (fun j h => (g.bags top j h).symm)
    (hx v mv) (hy v mv) (path.entry high) low

end
end AHC.Local
