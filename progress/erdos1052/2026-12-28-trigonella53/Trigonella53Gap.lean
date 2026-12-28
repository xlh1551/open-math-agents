import Trifolium53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

/-- Test the price after a choice of m of the thirteen optional small
vertices, with thirteen factors at least 2^28 and the rest at least 9600. -/
def tgnCut (a d x y m : ℕ) : Bool :=
  Bool.not ((y*a).blt (x*d)) ||
    (y*((9600+1)^(21-m-13)*((2^28)+1)^13)*(a*(2^500+1))).blt
      (x*(9600^(21-m-13)*(2^28)^13)*(d*2^500))

def tgnP (Z : Finset ℕ) := ∏ p ∈ Z, p
def tgnQ (Z : Finset ℕ) := ∏ p ∈ Z, (p+1)

theorem tgn_price (Z : Finset ℕ) : gerRep (tgnP Z) (tgnQ Z) (arnRatio Z) := by
  refine ⟨prod_pos fun _ _ => Nat.succ_pos _, ?_⟩
  unfold tgnP tgnQ arnRatio
  simp only [prod_div_distrib, Nat.cast_prod, Nat.cast_add, Nat.cast_one]

theorem tgn_gap : ∀ Y ∈ trfNext.powerset, Y.card ≤ 8 →
    tgnCut (nmxNum false tmxH50.1) (nmxDen false tmxH50.1)
      (tgnP trfBase * tgnP Y) (tgnQ trfBase * tgnQ Y) Y.card = true := by
  decide +kernel

theorem tgn_cap :
    (nrxU false tmxH50.1 / arnRatio trfBase).den * (2^28)^(21-12) ≤ 2^377 := by
  decide +kernel

theorem tgn_reject {Y : Finset ℕ} (sub : Y ⊆ trfNext) (small : Y.card ≤ 8)
    (strict : nrxU false tmxH50.1 < arnRatio trfBase * arnRatio Y)
    (upper : arnRatio trfBase * arnRatio Y *
      (nrxPart 9600 ^ (21-Y.card-13) * nrxPart (2^28) ^ 13) ≤
      nrxU false tmxH50.1 * (1+1/2^500)) : False := by
  have target := nmx_target false tmxH50.1
  have price := ger_mul (tgn_price trfBase) (tgn_price Y)
  have floor := ger_mul (ger_pow (nmx_part 9600) (21-Y.card-13)) (ger_pow (nmx_part (2^28)) 13)
  have high := ger_cmp (ger_mul price floor) (ger_mul target nmx_delta) upper
  have gap := tgn_gap Y (mem_powerset.mpr sub) small
  rw [tgnCut, nmx_strict target price strict, Bool.not_true, Bool.false_or, high] at gap
  exact Bool.false_ne_true gap

#print axioms tgn_price
#print axioms tgn_gap
#print axioms tgn_cap
#print axioms tgn_reject

end FiveSeedForest
