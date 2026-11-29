import FiveNoFiveDivisorCountBillion
import FiveBinaryBillionPilot
namespace FiveNoFive
open Finset

theorem billion_at_1777 {n : ℕ} {S : Finset ℕ} (D : Data n S) (dd : 1777∣padicValNat 2 n) :
    BillionPrimitive n S 1777 :=
  billion_divisor_of_rows D dd (by decide) (by decide) FiveBinaryBillionGrid.checked1777

theorem billion_counts_of_large_exponent {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (h13 : 13∣n) (big : 100000≤padicValNat 2 n) :
    5≤(large (ordinary n S) billionThreshold).card ∧
    ((4∣n.factorization 11 ∨ 73453∣1+11^n.factorization 11) →
      6≤(large (ordinary n S) billionThreshold).card) := by
  have b : 1≤(aboveBillion n S 2).card := by
    have h := billion_for_large_divisor D (dvd_refl (padicValNat 2 n)) big
    obtain ⟨q,oq,hi,bin,_⟩ := h
    have dv : q∣1+2^n.factorization 2 := by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using bin
    exact card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨oq,hi⟩,dv⟩⟩
  constructor
  · have sz : (S.erase 11).card=4 := by rcases D.shape with h|h <;> rw [h] <;> decide
    have bound := count_binary_with_billion_sources D (erase_subset 11 S)
      (fun z zm => billion_source_except_eleven D h13 (mem_of_mem_erase zm) (mem_erase.mp zm).1)
    omega
  · intro cond
    have sz : S.card=5 := by rcases D.shape with h|h <;> rw [h] <;> decide
    have roots (z : ℕ) (m : z∈S) : (aboveBillion n S z).Nonempty := by
      by_cases eq : z=11
      · subst z
        exact cond.elim (eleven_billion_of_four D h13) (eleven_billion_of_73453 D (by omega) h13)
      · exact billion_source_except_eleven D h13 m eq
    have bound := count_binary_with_billion_sources D (Subset.rfl) roots
    omega
end FiveNoFive
#print axioms FiveNoFive.billion_at_1777
#print axioms FiveNoFive.billion_counts_of_large_exponent
