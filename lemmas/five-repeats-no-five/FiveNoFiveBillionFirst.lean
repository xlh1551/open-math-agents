import FiveNoFiveBillionOrders
import FiveBillionTable19
import FiveBillionTable41
import FiveBillionTable53
import FiveBillionTable79
import FiveBillionTable11
namespace FiveNoFive
open Finset
theorem orderTable19 : orderTable 19 13 := by
  refine ⟨FiveBillion.keep19,FiveBillion.pass19,?_⟩
  intro q qm
  have all : FiveBillion.keep19.all (fun p => gridExceptions.contains p)=true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all q qm)

theorem orderTable41 : orderTable 41 13 := by
  refine ⟨FiveBillion.keep41,FiveBillion.pass41,?_⟩
  intro q qm
  have all : FiveBillion.keep41.all (fun p => gridExceptions.contains p)=true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all q qm)

theorem orderTable53 : orderTable 53 13 := by
  refine ⟨FiveBillion.keep53,FiveBillion.pass53,?_⟩
  intro q qm
  have all : FiveBillion.keep53.all (fun p => gridExceptions.contains p)=true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all q qm)

theorem orderTable79 : orderTable 79 12 := by
  refine ⟨FiveBillion.keep79,FiveBillion.pass79,?_⟩
  intro q qm
  have all : FiveBillion.keep79.all (fun p => gridExceptions.contains p)=true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all q qm)

theorem orderTable11 : orderTable 11 11 := by
  refine ⟨FiveBillion.keep11,FiveBillion.pass11,?_⟩
  intro q qm
  have all : FiveBillion.keep11.all (fun p => gridExceptions.contains p)=true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all q qm)

theorem main_billion_sources {n z : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (zm : z∈S) (n11 : z≠11) (n17 : z≠17) : (aboveBillion n S z).Nonempty := by
  have alt : z=19 ∨ z=41 ∨ z=53 ∨ z=79 := by
    rcases D.shape with h|h <;> rw [h] at zm <;> simp only [mem_insert,mem_singleton] at zm <;> omega
  rcases alt with rfl|rfl|rfl|rfl
  · exact billion_repeated_root D h13 zm (by decide : 0<13) (raisedExp19 D zm) orderTable19
  · exact billion_repeated_root D h13 zm (by decide : 0<13) (raisedExp41 D zm) orderTable41
  · exact billion_repeated_root D h13 zm (by decide : 0<13) (raisedExp53 D zm) orderTable53
  · exact billion_repeated_root D h13 zm (by decide : 0<12) (raisedExp79 D zm) orderTable79


theorem eleven_billion_of_four {n : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n)
    (four : 4∣n.factorization 11) : (aboveBillion n S 11).Nonempty := by
  have sm : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  exact billion_repeated_root D h13 sm (by decide : 0<11) (high_eleven_of_four D four) orderTable11

theorem three_billion_primes {n : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n) :
    3≤(large (ordinary n S) billionThreshold).card := by
  let R := (S.erase 11).erase 17
  have sub : R⊆S := (erase_subset ..).trans (erase_subset ..)
  have roots (z : ℕ) (zm : z∈R) := main_billion_sources D h13 (sub zm)
    (mem_erase.mp (mem_of_mem_erase zm)).1 (mem_erase.mp zm).1
  have sz : R.card=3 := by rcases D.shape with h|h <;> dsimp [R] <;> rw [h] <;> decide
  exact sz ▸ count_billion_sources D sub roots
end FiveNoFive
#print axioms FiveNoFive.three_billion_primes
