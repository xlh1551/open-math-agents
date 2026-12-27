import CardinalScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem crd_weight (n : ℕ) (S : Finset ℕ) :
    2^(∑ p ∈ crdOutside n S, n.factorization p) ≤
      ∏ p ∈ crdOutside n S, crdPower n p := by
  rw [←prod_pow_eq_pow_sum]
  apply prod_le_prod'
  intro p mem
  have pm : p ∈ n.primeFactors := (mem_sdiff.mp mem).1
  have pp := Nat.prime_of_mem_primeFactors pm
  exact Nat.pow_le_pow_left pp.two_le _

theorem crd_product (D : Data n S) :
    let T := sourceForest n S 2
    let O := crdOutside n S
    let m := padicValNat 2 n + 1 - charge T 2
    1 ≤ m ∧ m*2^m*(∏ p ∈ O, crdPower n p) ≤ (m*2^m)^(2^O.card) := by
  intro T O m
  obtain ⟨sub, count, _, eq⟩ := crd_range D
  have hit : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> simp
  have mp : 1 ≤ m := (card_pos.mpr ⟨11, sub hit⟩).trans_le count
  exact ⟨mp, crd_bound O (crdPower n) (fun _ h => crd_pos n h) (Nat.two_pow_pos m) mp count eq⟩

theorem crd_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    let K := oddCost S (sourceForest n S 2)
    let O := crdOutside n S
    S ⊆ O ∧ O.card ≤ 7*K ∧
      (∏ p ∈ O, crdPower n p) ≤ 2^(2^(9*K)) ∧
      (∑ p ∈ O, n.factorization p) ≤ 2^(9*K) ∧
      (∑ p ∈ S, n.factorization p) ≤ 2^(9*K) := by
  intro K O
  obtain ⟨sub, count, mcap, _⟩ := crd_range D
  obtain ⟨mp, bound⟩ := crd_product D
  have total := crd_scale (avn_complete D large).1 mcap count mp bound
  have weight := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp ((crd_weight n S).trans total)
  exact ⟨sub, count.trans mcap, total, weight,
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans weight⟩

#print axioms crd_weight
#print axioms crd_product
#print axioms crd_complete

end FiveSeedForest
