import CardinalComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem crs_limits (D : Data n S) (T : Finset ℕ) :
    11^oddCost S T ≤ aubOdd S T ∧ aubOdd S T ≤ 79^oddCost S T := by
  have bounds : ∀ s ∈ S, 11 ≤ s ∧ s ≤ 79 := by
    intro s sm
    rcases D.shape with h|h <;> rw [h] at sm <;>
      simp only [mem_insert, mem_singleton] at sm <;> omega
  unfold oddCost aubOdd
  rw [←prod_pow_eq_pow_sum, ←prod_pow_eq_pow_sum]
  exact ⟨prod_le_prod' (fun s sm => Nat.pow_le_pow_left (bounds s sm).1 _),
    prod_le_prod' (fun s sm => Nat.pow_le_pow_left (bounds s sm).2 _)⟩

theorem crs_price (D : Data n S) :
    let T := sourceForest n S 2
    let M := aubOdd S T
    let m := padicValNat 2 n + 1 - charge T 2
    M < 2^m ∧ 2^m < 2*M := by
  intro T M m
  obtain ⟨sub, _, _, eq⟩ := crd_range D
  have hit : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> simp
  have ne : (crdOutside n S).Nonempty := ⟨11, sub hit⟩
  obtain ⟨q, mem, least⟩ := (crdOutside n S).exists_min_image (crdPower n) ne
  refine ⟨(crd_min _ _ (Nat.two_pow_pos m) mem least eq).1, ?_⟩
  have count : charge T 2 + (crdOutside n S).card ≤ padicValNat 2 n + 1 := crd_count D
  have sum : charge T 2 + m = padicValNat 2 n + 1 := by unfold m; omega
  apply Nat.lt_of_mul_lt_mul_left (show 2^charge T 2 * 2^m < 2^charge T 2 * (2*M) from ?_)
  calc
    2^charge T 2 * 2^m = 2^padicValNat 2 n*2 := by rw [←pow_add, sum, pow_succ]
    _ < (2^charge T 2 * M)*2 := Nat.mul_lt_mul_of_pos_right (crd_head D) (by decide)
    _ = 2^charge T 2 * (2*M) := by ring

theorem crs_window (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3) :
    let m := padicValNat 2 n + 1 - charge (sourceForest n S 2) 2
    11 ≤ m ∧ m ≤ 19 := by
  intro m
  have bounds := crs_limits D (sourceForest n S 2)
  rw [cost] at bounds
  obtain ⟨lo, hi⟩ := crs_price D
  have first : 2^10 < 2^m := lt_of_le_of_lt
    (le_trans (by decide : 2^10 ≤ 11^3) bounds.1) lo
  have last : 2^m < 2^20 := hi.trans_le ((Nat.mul_le_mul_left 2 bounds.2).trans
    (by decide : 2*79^3 ≤ 2^20))
  have l := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp first
  have h := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp last
  omega

theorem crs_three (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3) :
    padicValNat 2 n + 1 - charge (sourceForest n S 2) 2 ≤ 19 :=
  (crs_window D cost).2

#print axioms crs_limits
#print axioms crs_price
#print axioms crs_window
#print axioms crs_three

end FiveSeedForest
