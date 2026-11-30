import FiveSuccessorAllExceptions
import FiveSuccessorBranchBudget
namespace FiveSuccessorCatalog
open FiveNoFive FivePrimeComplements FivePairPowers FermatSquarefree Finset
set_option maxHeartbeats 2000000

private theorem exceptional_three {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (m : p∈exceptional (padicValNat 2 n)) : 3≤(orderFamily n S p).card := by
  obtain ⟨mem,hi,comp,few⟩:=mem_filter.mp m
  obtain ⟨pp,pa,_⟩:=Nat.mem_primeFactors.mp mem
  exact (alternate_three D big h13 pp pa hi comp).resolve_left (by omega)

theorem small_and_descendant_count {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (ba : b∣padicValNat 2 n) :
    (large (2^b+1).primeFactors billionThreshold).card+2*(exceptional (padicValNat 2 n)).card+
      (∑z∈S,(aboveBillion n S z).card) ≤ (large (ordinary n S) billionThreshold).card := by
  have sub : large (2^b+1).primeFactors billionThreshold ⊆ aboveBillion n S 2 := by
    intro q m
    obtain ⟨mem,hi⟩:=mem_filter.mp m
    obtain ⟨qp,dv,_⟩:=Nat.mem_primeFactors.mp mem
    have hit:=dv.trans (binary_lift D ba)
    have q2 : q≠2 := by change 1000000000<q at hi;omega
    have om : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨qp,to_n qp q2 (hit.trans (seed D)),D.perfect.2.ne'⟩,q2,fun s => repeated_avoids_seed D s hit⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨om,hi⟩,by
      simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using hit⟩
  have direct:=card_le_card sub
  have all:=branch_budget D (fun _ => exceptional_three D big h13)
  omega

/-- Missing a second direct large factor yields two large children. After summing by order,
each exceptional prime index makes a net contribution of at least one additional large prime. -/
theorem total_with_exceptional {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (ba : b∣padicValNat 2 n) :
    (highOrderIndices b).card+pairWeight b+(compositeIndices b).card+
      (exceptional (padicValNat 2 n)).card+(∑z∈S,(aboveBillion n S z).card) ≤
      (large (ordinary n S) billionThreshold).card := by
  have localBound:=weighted_local_exact D big h13 ba
  have whole:=small_and_descendant_count D big h13 ba
  have partition:=card_sdiff_add_card_inter (compositeIndices b) (exceptional (padicValNat 2 n))
  have cap:=card_le_card (inter_subset_right (s₁:=compositeIndices b) (s₂:=exceptional (padicValNat 2 n)))
  omega
end FiveSuccessorCatalog
#print axioms FiveSuccessorCatalog.small_and_descendant_count
#print axioms FiveSuccessorCatalog.total_with_exceptional
