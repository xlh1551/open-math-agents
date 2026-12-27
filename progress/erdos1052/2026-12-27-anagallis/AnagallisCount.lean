import AnagallisRecover
import AnagallisShort
import AnagallisSize
import AnagallisPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem ang_unique {x y : ℕ×ℕ} {N : ℕ} {w : ℤ×ℤ}
    (hx : x∈angPairs N) (hy : y∈angPairs N)
    (cx : AngCode x.1 x.2 w.1 w.2) (cy : AngCode y.1 y.2 w.1 w.2) : x=y := by
  rcases x with ⟨d,t⟩
  rcases y with ⟨e,u⟩
  obtain ⟨dh,th⟩ := ang_mem.mp hx
  obtain ⟨eh,uh⟩ := ang_mem.mp hy
  obtain ⟨_,_,sq,dc⟩ := ang_good dh
  have ec := (ang_good eh).2.2.2
  change AngCode d t w.1 w.2 at cx
  change AngCode e u w.1 w.2 at cy
  have eq := ang_modulus dc ec cx cy
  subst e
  have root := ang_recover sq dc cx cy (mem_range.mp (mem_filter.mp th).1)
    (mem_range.mp (mem_filter.mp uh).1)
  exact Prod.ext rfl root

theorem ang_count (N : ℕ) : (∑ d∈angGood N,(angRoots d).card) ≤ 9*N := by
  by_cases np : 0<N
  · rw [←ang_pairs_card]
    have marks : ∀ x∈angPairs N,∃ w∈angBox N,AngCode x.1 x.2 w.1 w.2 := by
      rintro ⟨d,t⟩ h
      obtain ⟨hd,ht⟩ := ang_mem.mp h
      exact ang_encode hd ht
    choose! f picked using marks
    refine le_trans ?_ (ang_box_card np)
    apply card_le_card_of_injOn f
    · exact fun x hx => (picked x hx).1
    intro x hx y hy same
    have first := (picked x hx).2
    rw [same] at first
    exact ang_unique (w:=f y) hx hy first (picked y hy).2
  · have empty : angGood N=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨dp,du,_⟩ := ang_good hd
      omega
    simp [empty]

#print axioms ang_unique
#print axioms ang_count

end FiveSeedForest
