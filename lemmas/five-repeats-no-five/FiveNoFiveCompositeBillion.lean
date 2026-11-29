import FiveNoFiveFourthRoot
import FiveBinaryBillionSevenComplete
namespace FiveNoFive
open Finset

theorem billion_for_composite_divisor {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dd : d∣padicValNat 2 n) (one : 1<d) (np : ¬d.Prime) : BillionPrimitive n S d := by
  by_cases big : 100000≤d
  · exact billion_for_large_divisor D dd big
  have n7 : d≠7 := by rintro rfl; exact np (by decide)
  rcases small_divisor_shapes D dd (by omega) n7 (by omega) with ⟨p,_⟩|⟨p,pp,hi,e⟩
  · exact (np p).elim
  · subst d
    have pdiv : p∣padicValNat 2 n := (dvd_mul_left p 7).trans dd
    exact billion_divisor_of_rows D dd (by omega) (by omega)
      (FiveBinaryBillionGrid.sevenComplete p hi (by omega) hi pp (index_one_mod_six D pp pdiv))

theorem composite_billion_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
   ((padicValNat 2 n).divisors.filter (fun d => 1<d ∧ ¬d.Prime)).card ≤ (aboveBillion n S 2).card := by
  apply count_distinct_billion_orders
  intro d dm
  obtain ⟨m,hi,np⟩ := mem_filter.mp dm
  exact billion_for_composite_divisor D (Nat.dvd_of_mem_divisors m) hi np

end FiveNoFive
#print axioms FiveNoFive.billion_for_composite_divisor
#print axioms FiveNoFive.composite_billion_budget
