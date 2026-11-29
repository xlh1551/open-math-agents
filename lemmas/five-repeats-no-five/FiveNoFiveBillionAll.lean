import FiveNoFiveBillionFirst
import FiveBillionTable17
namespace FiveNoFive
open Finset
theorem orderTable17 : orderTable 17 9 := by
  refine ⟨FiveBillion.keep17,FiveBillion.pass17,?_⟩
  intro q qm
  have all : FiveBillion.keep17.all (fun p => gridExceptions.contains p)=true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all q qm)

theorem billion_source_except_eleven {n z : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (zm : z∈S) (n11 : z≠11) : (aboveBillion n S z).Nonempty := by
  by_cases eq : z=17
  · subst z
    exact billion_repeated_root D h13 zm (by decide : 0<9) (exp17_512 D h13 zm) orderTable17
  · exact main_billion_sources D h13 zm n11 eq

theorem four_billion_primes {n : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n) :
    4≤(large (ordinary n S) billionThreshold).card := by
  have sz : (S.erase 11).card=4 := by rcases D.shape with h|h <;> rw [h] <;> decide
  exact sz ▸ count_billion_sources D (erase_subset 11 S)
    (fun _ zm => billion_source_except_eleven D h13 (mem_of_mem_erase zm) (mem_erase.mp zm).1)

theorem five_billion_with_eleven {n : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (eleven : (aboveBillion n S 11).Nonempty) : 5≤(large (ordinary n S) billionThreshold).card := by
  have roots (z : ℕ) (zm : z∈S) : (aboveBillion n S z).Nonempty := by
    by_cases eq : z=11
    · exact eq ▸ eleven
    · exact billion_source_except_eleven D h13 zm eq
  have sz : S.card=5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  exact sz ▸ count_billion_sources D (Subset.rfl) roots

theorem five_billion_of_four {n : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (four : 4∣n.factorization 11) : 5≤(large (ordinary n S) billionThreshold).card :=
  five_billion_with_eleven D h13 (eleven_billion_of_four D h13 four)
end FiveNoFive
#print axioms FiveNoFive.four_billion_primes
#print axioms FiveNoFive.five_billion_of_four
