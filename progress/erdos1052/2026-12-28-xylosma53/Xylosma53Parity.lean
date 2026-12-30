import Xylosma53Balance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- Every vertex of the anchor forest is one modulo three. Its
shift thus contributes a sign in the reduced seed balance. -/
theorem xyl_parity (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (anchorForest n S).card % 2 = 0 ∧
    (anchorForest n S \ wmwKeys).card % 2 = 0 := by
  let T := sourceForest n S 2
  let H := anchorForest n S
  let j := charge T 2
  have shape := (scl_equality D large cost).1
  have vec : chvVector T 53 = tmxH50.1 := ((trx_complete D large cost).2 at60).2.1
  have m : aubOdd S T ≡ 1 [MOD 3] := by
    unfold T
    rw [←(mlw_index D shape).1, vec]
    decide +kernel
  have even : 2*(j/2) = j := by
    have odd := Nat.odd_iff.mp (arn_start D).odd
    change padicValNat 2 n + 1 - j = 60 at at60
    omega
  have two := (show 2^2 ≡ 1 [MOD 3] by decide).pow (j/2)
  rw [←pow_mul, even, one_pow] at two
  have same : ∀ q ∈ H, q ≡ 1 [MOD 3] := by
    intro q qm
    have res := (ced_spec D ((chr_anchor n S).1 qm)).2
    change q % 3 = 1 % 3
    omega
  have shifts : shiftProduct H ≡ 2^H.card [MOD 3] :=
    tgn_prod (Z := H) (f := fun p => p+1) (c := 2)
      (fun p pm => (same p pm).add_right 1)
  have left := (xyl_quotient D large cost at60).mul ((show 4 ≡ 1 [MOD 3] by decide).mul shifts)
  have right := (two.mul m).mul (wdr_prod same)
  have eq : arnU (padicValNat 2 n) * (4 * shiftProduct H) =
      (2^j * aubOdd S T) * ∏ q ∈ H, q := xyl_balance D
  rw [eq, one_mul, one_mul] at left
  rw [one_mul, one_mul] at right
  have parity := tgn_even (left.symm.trans right)
  have count := card_sdiff_add_card_eq_card (wmw_inside D large cost at60)
  rw [wmw_keys.1] at count
  change (anchorForest n S).card % 2 = 0 at parity
  exact ⟨parity, by omega⟩

#print axioms xyl_parity

end FiveSeedForest
