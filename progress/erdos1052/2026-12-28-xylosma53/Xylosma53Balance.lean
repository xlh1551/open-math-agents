import Xanthium53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- Divide out the factor three on the seed and product sides.
Its shift four is retained on the left. -/
theorem xyl_balance (D : Data n S) :
    let T := sourceForest n S 2
    let H := anchorForest n S
    arnU (padicValNat 2 n) * (4 * shiftProduct H) =
      (2^charge T 2 * aubOdd S T) * ∏ q ∈ H, q := by
  intro T H
  have three : 3 ∈ T := by
    unfold T sourceForest
    rw [canopy_seed]
    apply (arn_start D).base.inside 3 Nat.prime_three
    rw [arn_identity (arn_start D).odd]
    exact dvd_mul_right _ _
  have left : shiftProduct T = 4 * shiftProduct H :=
    (mul_prod_erase T (fun p : ℕ => p+1) three).symm
  have right : (∏ q ∈ T, q) = 3 * ∏ q ∈ H, q :=
    (mul_prod_erase T (fun p : ℕ => p) three).symm
  have h : (2^padicValNat 2 n+1) * shiftProduct T =
      (2^charge T 2 * aubOdd S T) * ∏ q ∈ T, q := crd_seed D
  rw [arn_identity (arn_start D).odd, left, right, mul_assoc, mul_left_comm
    (2^charge T 2 * aubOdd S T)] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h

theorem xyl_quotient (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    arnU (padicValNat 2 n) ≡ 1 [MOD 3] := by
  have one : ∀ p ∈ (arnU (padicValNat 2 n)).primeFactors, p ≡ 1 [MOD 3] := by
    intro p pm
    have res := (wdr_root D large cost at60 pm).2.2.1
    change p % 3 = 1 % 3
    omega
  have prod := wdr_prod one
  rwa [Nat.prod_primeFactors_of_squarefree (arn_squarefree D (arn_start D)).1] at prod

#print axioms xyl_balance
#print axioms xyl_quotient

end FiveSeedForest
