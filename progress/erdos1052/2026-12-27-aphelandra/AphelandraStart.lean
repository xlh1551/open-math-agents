import AphelandraBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

-- Factor certificate from FiveIndexPrimes0.prime5419.
theorem aph_5419 : Nat.Prime 5419 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13)
    (fs:=[(2,1),(3,2),(7,1),(43,1)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl <;> decide

-- Recheck the factor from FiveIndexExtraPrimes.prime4363953127297
-- with the Lucas certificate bundled in the portable dependencies.
theorem aph_lucas : Nat.Prime 4363953127297 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=42)
    (fs:=[(2,7),(3,1),(7,2),(127,1),(337,1),(5419,1)])
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u um
  simp only [List.mem_cons,List.not_mem_nil,or_false] at um
  rcases um with rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact aph_5419

-- The chain in FiveNoFiveSmallIndices.additionalIndex49.
theorem aph_no49 (D : Data n S) : ¬49∣padicValNat 2 n := by
  intro bad
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have hit := (by decide : 4363953127297∣2^49+1).trans (aty_lift odd bad)
  have qt := hit.trans (aph_initial D).dvd
  have out : 4363953127297∉S := fun m => repeated_avoids_seed D m hit
  have pr : Nat.Prime 829 := by decide
  have child := ordinary_successor D aph_lucas (by decide) out qt pr (by decide) (by decide)
  have ne : 829∉S := by rcases D.shape with h|h <;> rw [h] <;> simp
  exact D.noFive (ordinary_successor D pr (by decide) ne child (by decide) (by decide) (by decide))

theorem aph_start (D : Data n S) (large : 17≤padicValNat 2 n) :
    ∃ t : ℕ,t∣padicValNat 2 n ∧ t.Prime ∧ 13≤t ∧ t%6=1 := by
  let e := padicValNat 2 n
  have pick : ∃ t : ℕ,t∣e ∧ t.Prime ∧ t≠7 := by
    by_cases seven : 7∣e
    · obtain ⟨a,ha⟩ := seven
      have hi : 17≤e := large
      have pr := Nat.minFac_prime (show a≠1 by omega)
      have dv := Nat.minFac_dvd a
      refine ⟨a.minFac,dv.trans (ha.symm ▸ dvd_mul_left a 7),pr,?_⟩
      intro eq
      rw [eq] at dv
      apply aph_no49 D
      change 7*7∣e
      rw [ha]
      exact Nat.mul_dvd_mul_left 7 dv
    have hi : 17≤e := large
    exact ⟨e.minFac,Nat.minFac_dvd e,Nat.minFac_prime (by omega),fun h =>
      seven (h ▸ Nat.minFac_dvd e)⟩
  obtain ⟨t,dv,pr,ne⟩ := pick
  have res := index_one_mod_six D pr dv
  have := pr.two_le
  exact ⟨t,dv,pr,by omega,res⟩

#print axioms aph_5419
#print axioms aph_lucas
#print axioms aph_no49
#print axioms aph_start

end FiveSeedForest
