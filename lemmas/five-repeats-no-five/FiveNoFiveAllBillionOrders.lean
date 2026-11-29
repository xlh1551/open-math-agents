import FiveNoFiveCompositeBillion
import FiveBinaryBillionComplete
import FiveBinaryBillionSevenComplete
namespace FiveNoFive
open Finset

theorem billion_for_all_indices {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dd : d∣padicValNat 2 n) (one : d≠1) (seven : d≠7) : BillionPrimitive n S d :=
  billion_for_each_divisor FiveBinaryBillionGrid.complete FiveBinaryBillionGrid.sevenComplete D dd one seven

theorem billion_divisor_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    (highOrderIndices (padicValNat 2 n)).card ≤ (aboveBillion n S 2).card :=
  all_billion_divisor_count FiveBinaryBillionGrid.complete FiveBinaryBillionGrid.sevenComplete D

theorem billion_binary_existence {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) :
    ∃q∈ordinary n S, billionThreshold<q ∧ q∣2^(padicValNat 2 n)+1 := by
  obtain ⟨q,m,hi,hit,_⟩ := billion_for_all_indices D (dvd_refl (padicValNat 2 n)) (by omega) (by omega)
  exact ⟨q,m,hi,hit⟩

theorem five_billion_every_exponent {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    5≤(large (ordinary n S) billionThreshold).card ∧
    ((4∣n.factorization 11 ∨ 73453∣1+11^n.factorization 11) →
      6≤(large (ordinary n S) billionThreshold).card) :=
  billion_counts_from_coverage FiveBinaryBillionGrid.complete D big h13

theorem billion_combined_divisor_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n) :
    (highOrderIndices (padicValNat 2 n)).card + 4 ≤ (large (ordinary n S) billionThreshold).card := by
  have sz : (S.erase 11).card=4 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have lim := count_binary_with_billion_sources D (erase_subset 11 S)
    (fun z zm => billion_source_except_eleven D h13 (mem_of_mem_erase zm) (mem_erase.mp zm).1)
  have cnt := billion_divisor_budget D
  omega
end FiveNoFive
#print axioms FiveNoFive.billion_for_all_indices
#print axioms FiveNoFive.billion_divisor_budget
#print axioms FiveNoFive.billion_binary_existence
#print axioms FiveNoFive.five_billion_every_exponent
#print axioms FiveNoFive.billion_combined_divisor_budget
