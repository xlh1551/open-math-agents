import FiveNoFiveDivisorCases
import FiveBinaryBillionSevenCoverage
namespace FiveNoFive
open Finset

def highOrderIndices (a : ℕ) := (a.divisors.erase 1).erase 7

theorem count_distinct_billion_orders {n : ℕ} {S I : Finset ℕ}
    (has : ∀d∈I,BillionPrimitive n S d) : I.card≤(aboveBillion n S 2).card := by
  classical
  let T := aboveBillion n S 2
  let key (q : ℕ) := orderOf (2:ZMod q)/2
  have sub : I⊆T.image key := by
    intro d dm
    obtain ⟨q,oq,hi,bin,ord⟩ := has d dm
    have dv : q∣1+2^n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using bin
    apply mem_image.mpr
    refine ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨oq,hi⟩,dv⟩,?_⟩
    dsimp [key]
    rw [ord,Nat.mul_comm,Nat.mul_div_cancel _ (by decide : 0<2)]
  exact (card_le_card sub).trans card_image_le

theorem large_divisors_count {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    ((padicValNat 2 n).divisors.filter (fun d => 100000≤d)).card ≤ (aboveBillion n S 2).card := by
  apply count_distinct_billion_orders
  intro d m
  obtain ⟨dm,hi⟩ := mem_filter.mp m
  exact billion_for_large_divisor D (Nat.dvd_of_mem_divisors dm) hi

theorem billion_for_each_divisor (primeRows : FiveBinaryBillionGrid.IndexRange 1777 71000)
    (sevenRows : FiveBinaryBillionGrid.SevenRange 1777 14286) {n d : ℕ} {S : Finset ℕ}
    (D : Data n S) (dd : d∣padicValNat 2 n) (lo : d≠1) (n7 : d≠7) : BillionPrimitive n S d := by
  by_cases large : 100000≤d
  · exact billion_for_large_divisor D dd large
  rcases small_divisor_shapes D dd lo n7 (by omega) with ⟨dp,_⟩|⟨p,pp,hi,e⟩
  · exact billion_binary_index_from_coverage primeRows D dp dd n7
  · subst d
    have pdiv : p∣padicValNat 2 n := (dvd_mul_left p 7).trans dd
    exact billion_divisor_of_rows D dd (by omega) (by omega) (sevenRows p hi (by omega) hi pp (index_one_mod_six D pp pdiv))

theorem all_billion_divisor_count (primeRows : FiveBinaryBillionGrid.IndexRange 1777 71000)
    (sevenRows : FiveBinaryBillionGrid.SevenRange 1777 14286) {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    (highOrderIndices (padicValNat 2 n)).card ≤ (aboveBillion n S 2).card := by
  apply count_distinct_billion_orders
  intro d m
  obtain ⟨n7,rest⟩ := mem_erase.mp m
  obtain ⟨n1,dm⟩ := mem_erase.mp rest
  exact billion_for_each_divisor primeRows sevenRows D (Nat.dvd_of_mem_divisors dm) n1 n7

end FiveNoFive
#print axioms FiveNoFive.large_divisors_count
#print axioms FiveNoFive.all_billion_divisor_count
