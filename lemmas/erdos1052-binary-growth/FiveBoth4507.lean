import FiveBothOrderFacts0
import FiveNoFiveObstruction

namespace FiveBothOrders
open FiveNoFive

/-- An explicit forbidden divisor of the binary seed rules out the one
order for which the candidate prime exceeds the square of its weight. -/
theorem no4507 {n : ℕ} {S : Finset ℕ} (D : Data n S) : ¬4507∣padicValNat 2 n := by
  exact badIndex_divisor (v:=11870428433) (by decide) (by decide +kernel) D

theorem exception_absent {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    ¬97378243∣2^(padicValNat 2 n)+1 := by
  intro hit
  have res := D.residue
  have h := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord97378243] at h
  exact no4507 D h

end FiveBothOrders
#print axioms FiveBothOrders.no4507
#print axioms FiveBothOrders.exception_absent
