import AsymptoticHadwiger.Leaves
namespace AHC.Path
open Finset
noncomputable section
variable {ι : Type} {G : SimpleGraph ℕ} {D S T U V X Y E O : Finset ℕ} {a b x y z : ℕ}
  {hit : ι → ℕ → Prop} {w : ℕ → ℝ} {r : ℝ} {F : Set ι} {c : ℕ → Bool}


def withColour (c : ℕ → Bool) (z : ℕ) (b : Bool) (x : ℕ) := if x = z then b else c x

theorem Proper.insert (p : Proper G D c) (n : z ∉ D) {k : Bool}
    (all : ∀ v ∈ D, G.Adj v z → c v ≠ k) :
    Proper G (insert z D) (withColour c z k) := by
  have nz (v) (m : v ∈ D) : v ≠ z := by rintro rfl; contradiction
  intro u mu v mv e
  rcases mem_insert.mp mu with rfl|m <;> rcases mem_insert.mp mv with rfl|l
  · exact (e.ne rfl).elim
  · simpa [withColour,nz _ l] using (all _ l e.symm).symm
  · simpa [withColour,nz _ m] using all _ m e
  simpa [withColour,nz _ m,nz _ l] using p m l e

theorem Growth.end_arm (h : Growth G (insert z D) w hit r) (j : Joined G D)
    (nz : z ∉ D) (ma : Marked hit (insert z D) a) (mz : Marked hit (insert z D) z)
    (ca : a ∈ D) (p : Proper G D c) (touch : ∃ v ∈ D, G.Adj v z) :
    ∃ S ⊆ D, Joined G (insert z S) ∧ a ∈ S ∧ ∀ v ∈ S, G.Adj v z → c v ≠ c a := by
  obtain ⟨S,s,jS,t,_,x,m,e,only⟩ := j.first ca touch
  have con := jS.add m e
  have n : z ∉ S := fun i => nz (s i)
  have col := (p.mono s).insert n (k := !(c x)) (by
    intro v k b
    rw [only v k b]
    cases c x <;> decide)
  have eq := h.same (insert_subset_insert _ s) con col (mem_insert_of_mem t)
    (mem_insert_self _ _) ma mz
  have ne : a ≠ z := by rintro rfl; contradiction
  simp [withColour,ne] at eq
  refine ⟨S,s,con,t,?_⟩
  intro v k b
  rw [only v k b,eq]
  cases c x <;> decide

theorem Growth.adj_excluded (h : Growth G D w hit r) (aD : a ∈ D) (zD : z ∈ D)
    (ma : Marked hit D a) (mz : Marked hit D z) : ¬G.Adj a z := by
  intro e
  have j : Joined G {a,z} := .add (.single z) (mem_singleton_self _) e.symm
  have p : Proper G {a,z} (fun i => decide (i = a)) := by
    intro u m v n f
    simp only [mem_insert,mem_singleton] at m n
    rcases m with rfl|rfl <;> rcases n with rfl|rfl <;> simp_all [e.ne.symm]
  have eq := h.same (insert_subset aD (singleton_subset_iff.mpr zD)) j p
    (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) ma mz
  simp [e.ne.symm] at eq
end
end AHC.Path
