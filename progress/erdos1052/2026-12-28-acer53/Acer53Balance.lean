import Acanthus53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {n x y : ℕ} {S Y : Finset ℕ}

def acrM : ℕ := chvProduct 53 tmxH50.1

/-- Any positive-denominator representation of the prefix ratio can
replace the original products after clearing denominators. -/
theorem acr_cross (price : gerRep x y (arnRatio Y)) :
    x * tgnQ Y = tgnP Y * y := by
  have other := tgn_price Y
  have yp : 0 < (y:ℚ) := by exact_mod_cast price.1
  have qp : 0 < (tgnQ Y:ℚ) := by exact_mod_cast other.1
  exact_mod_cast (div_eq_div_iff yp.ne' qp.ne').mp (price.2.trans other.2.symm)

/-- Keep the whole remaining product, including the repeated powers.
This form retains information modulo small integers. -/
theorem acr_balance (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (sub : Y ⊆ crdOutside n S \ S) (price : gerRep x y (arnRatio Y)) :
    let H := crdOutside n S \ Y
    acrM*y * (∏ p ∈ H, (crdPower n p+1)) = 2^60*x * ∏ p ∈ H, crdPower n p := by
  intro H
  let P := ∏ p ∈ H, crdPower n p
  let Q := ∏ p ∈ H, (crdPower n p+1)
  have shape := (scl_equality D large cost).1
  have vec : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  have M : aubOdd S (sourceForest n S 2) = acrM := by
    rw [←(mlw_index D shape).1, vec]; rfl
  have plain (p : ℕ) (pm : p ∈ Y) : crdPower n p = p :=
    (crl_plain D (mem_sdiff.mp (sub pm)).1 (mem_sdiff.mp (sub pm)).2).1
  have inside := sub.trans (sdiff_subset : crdOutside n S \ S ⊆ crdOutside n S)
  have powers : P*tgnP Y = ∏ p ∈ crdOutside n S, crdPower n p := by
    rw [←prod_sdiff (f := crdPower n) inside]
    exact congrArg (P * ·) (prod_congr rfl (fun p pm => (plain p pm).symm))
  have shifts : Q*tgnQ Y = ∏ p ∈ crdOutside n S, (crdPower n p+1) := by
    rw [←prod_sdiff (f := fun p => crdPower n p+1) inside]
    exact congrArg (Q * ·) (prod_congr rfl (fun p pm => by rw [plain p pm]))
  have bal : acrM * (Q*tgnQ Y) = 2^60 * (P*tgnP Y) := by
    rw [powers, shifts, ←at60, ←M]
    exact (crd_range D).2.2.2
  change acrM*y*Q = 2^60*x*P
  apply Nat.eq_of_mul_eq_mul_right (tgn_price Y).1
  calc
    _ = y*(acrM*(Q*tgnQ Y)) := by ring
    _ = 2^60*P*(tgnP Y*y) := by rw [bal]; ring
    _ = _ := by rw [←acr_cross price]; ring

#print axioms acr_cross
#print axioms acr_balance

end FiveSeedForest
