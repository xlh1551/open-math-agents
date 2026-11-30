import FiveShiftCollectionProduct
import FiveShiftPacked41Weight
import FiveShiftPacked53Weight
namespace FiveOrderSeparation
open FiveNoFive FiveShiftPaths FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- All ordinary small factors together cost at most a fixed number of bits,
independently of the number or sizes of the eligible prime roots. -/
theorem uniform_mass {n : ℕ} {S I : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (eligible : ∀p∈I,p.Prime ∧ p∣padicValNat 2 n ∧ (block p).Prime) :
    2^(∑p∈I,(p-2)) < 33^I.card * 2^(if S={11,17,19,41,79} then 548 else 607) *
      (∏q∈I.biUnion bigSuccessors,q) := by
  have limit : (∏q∈I.biUnion smallSuccessors,q) < 2^(if S={11,17,19,41,79} then 548 else 607) := by
    rcases D.shape with eq|eq
    · rw [if_pos eq]
      exact Packed41.product_limit D eq big h13 (collection_small_facts eligible)
    · have ne : S≠{11,17,19,41,79} := by rw [eq];decide
      rw [if_neg ne]
      exact Packed53.product_limit D eq big h13 (collection_small_facts eligible)
  have positive : 0<∏q∈I.biUnion bigSuccessors,q := by
    apply prod_pos
    intro q qm
    obtain ⟨p,pm,m⟩:=mem_biUnion.mp qm
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp m).1).pos
  calc 2^(∑p∈I,(p-2)) = ∏p∈I,2^(p-2) := (prod_pow_eq_pow_sum ..).symm
       _ ≤ ∏p∈I,(2^(p-2)+1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
       _ = _ := collection_product D eligible
       _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left limit (by positivity)) positive
end FiveOrderSeparation
#print axioms FiveOrderSeparation.uniform_mass
