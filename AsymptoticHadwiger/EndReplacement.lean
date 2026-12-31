import AsymptoticHadwiger.CoverOne
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}


def FullAt (G : SimpleGraph ℕ) (hit : ι → ℕ → Prop) (D : Finset ℕ) (a x z : ℕ) :=
  CoversAt hit D a z ∧ ∀ v ∈ D.erase a, G.Adj v z ↔ v = x

def MinimumFor (G : SimpleGraph ℕ) (hit : ι → ℕ → Prop) (F : Set ι)
    (D : Finset ℕ) (z : ℕ) :=
  Meets hit F D ∧ ∀ T ⊆ insert z D, Joined G T → Meets hit F T → D.card ≤ T.card

theorem MinimumFor.shorter (mn : MinimumFor G hit F D z) (aD : a ∈ D)
    (bD : b ∈ D) (ne : a ≠ b) (con : Joined G ((D.erase a).erase b))
    (edge : ∃ v ∈ (D.erase a).erase b, G.Adj v z) :
    ∃ i ∈ F, ¬hit i z ∧ ∀ v ∈ (D.erase a).erase b, ¬hit i v := by
  obtain ⟨u,m,e⟩ := edge
  have t := con.add m e
  have fail : ¬Meets hit F (insert z ((D.erase a).erase b)) := by
    intro all
    have bound := mn.2 _ (insert_subset_insert _ ((erase_subset _ _).trans
      (erase_subset _ _))) t all
    have c := card_erase_add_one aD
    have d := card_erase_add_one (mem_erase.mpr ⟨ne.symm,bD⟩)
    have k := card_insert_le z ((D.erase a).erase b)
    omega
  unfold Meets at fail
  push Not at fail
  obtain ⟨i,l,s⟩ := fail
  exact ⟨i,l,s _ (mem_insert_self _ _),fun v h => s v (mem_insert_of_mem h)⟩

theorem MinimumFor.replace (mn : MinimumFor G hit F D z) (l : LeafAt G D a x)
    (con : Joined G ((D.erase a).erase x))
    (later : ∀ i ∈ F, hit i x → ∃ v ∈ (D.erase a).erase x, hit i v)
    (touch : ∃ v ∈ D.erase a, G.Adj v z)
    (all : CoversAt hit D a z) : FullAt G hit D a x z := by
  have only (v) (m : v ∈ D.erase a) (e : G.Adj v z) : v = x := by
    by_contra ne
    obtain ⟨i,f,miss,out⟩ := mn.shorter l.1 l.2.1 l.2.2.1.ne con
      ⟨v,mem_erase.mpr ⟨ne,m⟩,e⟩
    have uniq (u) (h : u ∈ D) (k : hit i u) : u = a := by
      by_contra n
      by_cases eq : u = x
      · obtain ⟨t,p,q⟩ := later i f (eq ▸ k)
        exact out t p q
      exact out _ (mem_erase.mpr ⟨eq,mem_erase.mpr ⟨n,h⟩⟩) k
    obtain ⟨u,h,k⟩ := mn.1 i f
    exact miss (all i ⟨uniq _ h k ▸ k,uniq⟩)
  obtain ⟨u,m,e⟩ := touch
  exact ⟨all,fun v h => ⟨only v h,fun eq => ((only _ m e).trans eq.symm) ▸ e⟩⟩

theorem Growth.different_profiles (h : Growth G U w hit r)
    (au : a ∈ U) (bu : b ∈ U) {i k : ι} (hi : hit i a) (ni : ¬hit i b)
    (hk : hit k b) (nk : ¬hit k a) : ¬G.Adj a b := by
  have sub : {a,b} ⊆ U := insert_subset au (singleton_subset_iff.mpr bu)
  apply (h.restrict sub).adj_excluded (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _))
  · exact ⟨i,hi,fun v m s => (mem_insert.mp m).resolve_right (fun e => ni (mem_singleton.mp e ▸ s))⟩
  exact ⟨k,hk,fun v m s => mem_singleton.mp ((mem_insert.mp m).resolve_left
    (fun e => nk (e ▸ s)))⟩

theorem TwoLeaves.both_nonadjacent (l : TwoLeaves G D a b x y)
    (mn : MinimumFor G hit F D z) (h : Growth G (insert z D) w hit r)
    (touch : ∃ v ∈ D, v ≠ a ∧ v ≠ b ∧ G.Adj v z)
    (sa : SharesAt hit D a z) (sb : SharesAt hit D b z)
    (ca : CoversAt hit D a z) (cb : CoversAt hit D b z) :
    ¬G.Adj a z ∧ ¬G.Adj b z := by
  obtain ⟨v,m,u,t,e⟩ := touch
  have conn := (l.right.remove_other l.diff.symm l.other).delete (l.left.delete l.joined)
  obtain ⟨i,f,n,out⟩ := mn.shorter l.left.1 l.right.1 l.diff conn
    ⟨v,mem_erase.mpr ⟨t,mem_erase.mpr ⟨u,m⟩⟩,e⟩
  have bound (x) (d : x ∈ D) (c : hit i x) : x = a ∨ x = b := by
    by_contra! ne
    exact out _ (mem_erase.mpr ⟨ne.2,mem_erase.mpr ⟨ne.1,d⟩⟩) c
  obtain ⟨w,mw,k⟩ := mn.1 i f
  have ia : hit i a := by
    by_contra p
    have uniq (x) (d : x ∈ D) (c : hit i x) := (bound x d c).resolve_left (fun e => p (e ▸ c))
    exact n (cb i ⟨uniq _ mw k ▸ k,uniq⟩)
  have ib : hit i b := by
    by_contra p
    have uniq (x) (d : x ∈ D) (c : hit i x) := (bound x d c).resolve_right (fun e => p (e ▸ c))
    exact n (ca i ⟨uniq _ mw k ▸ k,uniq⟩)
  obtain ⟨j,aj,hj⟩ := sa
  obtain ⟨k,bk,hk⟩ := sb
  exact ⟨h.different_profiles (mem_insert_of_mem l.left.1) (mem_insert_self _ _) ia n hk
    (fun t => l.diff (bk.2 _ l.left.1 t)),
    h.different_profiles (mem_insert_of_mem l.right.1) (mem_insert_self _ _) ib n hj
    (fun t => l.diff.symm (aj.2 _ l.right.1 t))⟩
end
end AHC.Path
