import AsymptoticHadwiger.EndChoices

namespace AHC.State.Sample
open Finset AHC.Path
noncomputable section
open scoped Classical
variable {p : Params} {F : SimpleGraph ℕ} {U : Names} {d : Data}
  {y z δ : ℝ} {C P B S T W : Names} {k n x v u i j h q : ℕ}
  {L : ℕ → ℕ → Prop} {J K : Set ℕ} {f : ℕ → ℕ}
variable {A : Names} {b : ℕ}

namespace Comparison
variable (c : Comparison p d y δ L C P B J k f n x i h)
include c

theorem uncovered (t : OrderTests p d y δ z k)
    (m : EndChoices p d y L P B A J K f n x h u b)
    (s : FinalSample p d y L P B S J (f n) x i h q) (qk : q ∈ K)
    (a : Gateway p d y P B S f n x v) (va : v ∈ A)
    (choose : reaches d.G b S → v = b) :
    ∃ j ∈ K, ¬AHC.Path.contact L S j ∧ ∀ w ∈ A, ∀ l ∈ K, ¬L l w := by
  obtain ⟨F,U,vld⟩ := t.extremal
  have ba := m.top ⟨v,va⟩
  have av := m.left _ va
  have hv := (m.full _ va).1 _ c.start
  have data := c.data t.bounds vld t.room s a av hv
  obtain ⟨⟨j,rj,pr,no⟩,⟨l,pl,lx,lv⟩⟩ := t.routes c.setup data
  have qv : ¬L q v := fun hit => (m.pair v va q qk hit l pl).1.elim lx lv
  have g := c.growth t.bounds vld t.room
  have e := c.entrance s
  have iv : L i v := (e.sees_both g a.mem (c.odd a.odd) a.link qv).2
  have rep : j ∈ J := (Set.mem_insert_iff.mp rj).resolve_left (by
    rintro rfl; exact no ⟨v,mem_insert_self _ _,iv⟩)
  have absent : ¬AHC.Path.contact (restricted L (insert i J)) (middle P f n) ⟨j,rj⟩ := by
    rintro ⟨w,r,k⟩
    exact (mem_erase.mp r).1 (pr.2 w (mem_erase.mp (mem_erase.mp r).2).2 k)
  have out : f 0 ∉ S := fun k => s.avoid ⟨_,k,c.start.1⟩
  obtain ⟨ju,jb⟩ := e.representative (k:=(⟨j,rj⟩ : ↥(insert i J))) g a.mem (c.odd a.odd) a.link qv av.symm
    out absent no m.mem (c.odd m.edge) m.missed (m.avoids _ qk) (m.sub ba)
    (m.clique _ va _ ba) choose (c.small_if_hit t m ba s.priv qk)
  refine ⟨j,m.include_miss _ rep pr ju jb,?_,?_⟩
  · rintro ⟨w,k,l⟩
    exact no ⟨w,mem_insert_of_mem k,l⟩
  intro w wa l lk hit
  exact (m.pair _ wa l lk hit j pr).2.elim ju (fun seen => jb (m.large _ wa _ seen))

theorem initial_vertex (t : OrderTests p d y δ z k)
    (m : EndChoices p d y L P B A J K f n x h u b)
    (s : FinalSample p d y L P B S J (f n) x i h q) (qk : q ∈ K)
    (a : RetainedGate p d y L P B S A f n x v q) :
    v ∈ A ∧ (∀ l ∈ K, ¬L l v) ∧ ∃ j ∈ K, ¬AHC.Path.contact L S j := by
  obtain ⟨_,_,_,va⟩ := c.classify t m s qk a
  have res : ∃ j ∈ K, ¬AHC.Path.contact L S j ∧ ∀ w ∈ A, ∀ l ∈ K, ¬L l w := by
    by_cases hit : reaches d.G b S
    · have ba := m.top ⟨_,va⟩
      have full := m.full _ ba
      have path := c.setup.first
      obtain ⟨l,_,_⟩ := path.line.ends path.eq path.len path.growth path.left path.right
      have nb : b ∉ S := fun k => s.avoid ⟨_,k,full.1 _ c.start⟩
      have edge := (full.2 _ (mem_erase.mpr ⟨l.left.2.2.1.ne.symm,l.left.2.1⟩)).mpr rfl
      have odd : reaches d.G b (parity f n 1) :=
        ⟨_,in_parity.mpr ⟨1,path.len,rfl,rfl⟩,edge.symm⟩
      exact c.uncovered t m s qk ⟨m.sub ba,m.out _ ba,nb,odd,hit,m.safe _ ba⟩ ba (fun _ => rfl)
    exact c.uncovered t m s qk a.toGateway va (fun f => (hit f).elim)
  obtain ⟨j,jk,no,all⟩ := res
  exact ⟨va,all _ va,j,jk,no⟩

end Comparison
end
end AHC.State.Sample
