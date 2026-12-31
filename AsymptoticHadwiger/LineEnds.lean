import AsymptoticHadwiger.EndReplacement
import AsymptoticHadwiger.Contacts
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}
variable {f : ℕ → ℕ} {n : ℕ}


structure EndData (G : SimpleGraph ℕ) (D : Finset ℕ) (hit : ι → ℕ → Prop) (a x : ℕ) : Prop where
  leaf : LeafAt G D a x
  conn : Joined G ((D.erase a).erase x)
  skip : ∀ i, hit i x → ∃ v ∈ (D.erase a).erase x, hit i v

theorem Line.erase_two (l : Line G D f n) (eq : vertices f n = D) {i k : ℕ}
    (il : i ≤ n) (kl : k ≤ n)
    (side : (i = 0 ∧ k = 1) ∨ (i = n ∧ k+1 = n)) (h : 2 ≤ n) :
    LeafAt G D (f i) (f k) ∧ Joined G ((D.erase (f i)).erase (f k)) := by
  have idx (x) (m : x ∈ D) := mem_vertices.mp (show x ∈ vertices f n by rwa [eq])
  have first : LeafAt G D (f i) (f k) := by
    refine ⟨l.inside _ il,l.inside _ kl,(l.adj _ il _ kl).mpr (by omega),?_⟩
    intro v m e
    obtain ⟨j,u,rfl⟩ := idx v m
    have := (l.adj i il _ u).mp e
    exact congrArg f (by omega)
  let j := if i = 0 then 2 else n-2
  have jj : j ≤ n := by unfold j; split <;> omega
  have diff (v) (t : v ≤ n) (u : v ≠ i) : f v ∈ D.erase (f i) :=
    mem_erase.mpr ⟨fun e => u (l.inj _ t _ il e),l.inside v t⟩
  have next' : LeafAt G (D.erase (f i)) (f k) (f j) := by
    refine ⟨diff k kl (by omega),diff j jj (by unfold j; split <;> omega),
      (l.adj _ kl _ jj).mpr (by unfold j; split <;> omega),?_⟩
    intro v m e
    obtain ⟨u,b⟩ := mem_erase.mp m
    obtain ⟨p,t,rfl⟩ := idx _ b
    have ne : p ≠ i := fun a => u (congrArg f a)
    have := (l.adj _ kl _ t).mp e
    exact congrArg f (by unfold j; split <;> omega)
  exact ⟨first,next'.delete (first.delete (eq ▸ l.joined))⟩

theorem Line.ends (l : Line G D f n) (eq : vertices f n = D) (len : 0 < n)
    (g : Growth G D w hit r) (left : Marked hit D (f 0)) (right : Marked hit D (f n)) :
    TwoLeaves G D (f 0) (f n) (f 1) (f (n-1)) ∧
      EndData G D hit (f 0) (f 1) ∧ EndData G D hit (f n) (f (n-1)) := by
  have hyp := (l.number g len left right).toHyp
  have even : n%2 = 0 := even_length hyp
  have bound : 2 ≤ n := by omega
  obtain ⟨a,b⟩ := l.erase_two eq (i:=0) (k:=1) (by omega) len (.inl ⟨rfl,rfl⟩) bound
  obtain ⟨c,d⟩ := l.erase_two eq (i:=n) (k:=n-1) le_rfl (by omega)
    (.inr ⟨rfl,by omega⟩) bound
  have diff (i k) (u : i ≤ n) (v : k ≤ n) (ne : i ≠ k) : f i ≠ f k :=
    fun e => ne (l.inj _ u _ v e)
  refine ⟨⟨a,c,diff _ _ (by omega) le_rfl (by omega),diff _ _ len le_rfl (by omega),
    diff _ _ (by omega) (by omega) (by omega),eq ▸ l.joined⟩,⟨a,b,?_⟩,⟨c,d,?_⟩⟩
  · intro i h
    obtain ⟨j,k,t,_,m,_,e,u,_⟩ := first_last hyp i ⟨1,len,h⟩
    change k ≤ n at t
    have v := (u 1 len h).2
    exact ⟨f k,mem_erase.mpr ⟨diff _ _ t len (by omega),mem_erase.mpr
      ⟨diff _ _ t (by omega) (by omega),l.inside k t⟩⟩,m⟩
  intro i h
  obtain ⟨j,k,_,m,_,e,_,u,_⟩ := first_last hyp i ⟨n-1,Nat.sub_le _ _,h⟩
  have v := (u (n-1) (Nat.sub_le _ _) h).1
  have t : j ≤ n := by omega
  exact ⟨f j,mem_erase.mpr ⟨diff _ _ t (by omega) (by omega),mem_erase.mpr
    ⟨diff _ _ t le_rfl (by omega),l.inside j t⟩⟩,m⟩
end
end AHC.Path
