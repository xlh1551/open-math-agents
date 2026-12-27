import CardinalBalance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n A B d : ℕ} {S : Finset ℕ}

theorem crd_count (D : Data n S) :
    charge (sourceForest n S 2) 2 + (crdOutside n S).card ≤ padicValNat 2 n + 1 := by
  let O := crdOutside n S
  let T := sourceForest n S 2
  have co : Nat.Coprime 2 (∏ p ∈ O, crdPower n p) :=
    Nat.coprime_prod_right_iff.mpr fun _ m => Nat.coprime_two_left.mpr (crd_odd m)
  have hit : 2^O.card ∣ ∏ p ∈ O, (crdPower n p+1) := by
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro p m
    have := Nat.odd_iff.mp (crd_odd m)
    omega
  have div : 2^(charge T 2+O.card) ∣ 2^(padicValNat 2 n+1) := by
    apply (co.pow_left _).dvd_of_dvd_mul_right
    rw [←crd_balance D, pow_add]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hit _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_dvd (by positivity) div)

theorem crd_price (D : Data n S) (T : Finset ℕ) :
    aubOdd S T ≤ 2^(7*oddCost S T) := by
  unfold aubOdd oddCost
  rw [pow_mul, ←prod_pow_eq_pow_sum]
  apply prod_le_prod'
  intro s m
  apply Nat.pow_le_pow_left
  rcases D.shape with h|h <;> rw [h] at m <;>
    simp only [mem_insert, mem_singleton] at m <;> omega

theorem crd_range (D : Data n S) :
    let T := sourceForest n S 2
    let K := oddCost S T
    let O := crdOutside n S
    let m := padicValNat 2 n + 1 - charge T 2
    let M := aubOdd S T
    S ⊆ O ∧ O.card ≤ m ∧ m ≤ 7*K ∧
      M * (∏ p ∈ O, (crdPower n p + 1)) = 2^m * ∏ p ∈ O, crdPower n p := by
  intro T K O m M
  have count : charge T 2 + O.card ≤ padicValNat 2 n + 1 := crd_count D
  have bound : 2^padicValNat 2 n < (2:ℕ)^(charge T 2 + 7*K) := by
    rw [pow_add]
    exact (crd_head D).trans_le (Nat.mul_le_mul_left _ (crd_price D T))
  have cap := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound
  have sum : charge T 2 + m = padicValNat 2 n + 1 := by unfold m; omega
  refine ⟨crd_cover D, by omega, by omega, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^charge T 2 by positivity)
  rw [←mul_assoc _ (2^m), ←pow_add, sum]
  exact crd_balance D

#print axioms crd_count
#print axioms crd_price
#print axioms crd_range

end FiveSeedForest
