import FiveBinaryResidueCount
namespace FivePrimeComplements
open FiveNoFive FivePairPowers FermatSquarefree Finset
set_option maxRecDepth 12000

theorem all_low_indices {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (ba : b∣padicValNat 2 n) (low : n.factorization 11=2) :
    compositeIndices b=b.primeFactors.filter (7<·) := by
  ext p
  constructor
  · intro m
    obtain ⟨pf,hi,_⟩:=mem_filter.mp m
    exact mem_filter.mpr ⟨pf,hi⟩
  · intro m
    obtain ⟨pf,hi⟩:=mem_filter.mp m
    obtain ⟨pp,pb,_⟩:=Nat.mem_primeFactors.mp pf
    exact mem_filter.mpr ⟨pf,hi,fun prime => (by omega : p≠7)
      ((prime_block_only_seven D big h13 low pp (pb.trans ba)).mp prime)⟩

/-- All entries are computable from b. The single possible loss also disappears when 7 divides a. -/
theorem low_prime_count {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (ba : b∣padicValNat 2 n) (low : n.factorization 11=2) :
    (highOrderIndices b).card+pairWeight b+(b.primeFactors.filter (7<·)).card ≤
      (large (2^b+1).primeFactors billionThreshold).card +
        (if 59494867∣b ∧ ¬7∣padicValNat 2 n then 1 else 0) := by
  rw [←all_low_indices D big h13 ba low]
  by_cases h7 : 7∣padicValNat 2 n
  · simpa only [h7,not_true_eq_false,and_false,if_false,Nat.add_zero] using weighted_loss_zero D big h13 ba h7 low
  by_cases hb : 59494867∣b
  · have cap : exceptional (padicValNat 2 n)⊆{59494867} :=
      fun _ m => mem_singleton.mpr (sole_low_candidate D big h13 low m)
    have size : (exceptional (padicValNat 2 n)).card≤1 := by simpa only [card_singleton] using card_le_card cap
    simpa only [hb,h7,not_false_eq_true,and_self,if_true] using weighted_with_loss D big h13 ba size
  · have dis : Disjoint (compositeIndices b) (exceptional (padicValNat 2 n)) := by
      apply disjoint_left.mpr
      intro p pm em
      obtain rfl:=sole_low_candidate D big h13 low em
      exact hb (Nat.dvd_of_mem_primeFactors (mem_filter.mp pm).1)
    have eq:=Finset.sdiff_eq_self_of_disjoint dis
    simpa only [hb,false_and,if_false,Nat.add_zero,eq] using weighted_local_exact D big h13 ba
end FivePrimeComplements
#print axioms FivePrimeComplements.low_prime_count
