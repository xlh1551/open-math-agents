import ArnicaSeed

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n b c F : ℕ} {S : Finset ℕ}

theorem arn_cost_split (D : Data n S) (seed : ArnSeed n S c) (base : 3≤b)
    (lt : b<c) (div : b∣c) (eq : arnU c=arnU b*F) :
    arnCost n S b<arnCost n S c := by
  have ob := seed.odd.of_dvd_nat div
  have src : (2^b+1)*F=2^b*2^(c-b)+1 := by
    rw [←pow_add,Nat.add_sub_of_le lt.le,arn_identity seed.odd,eq,
      arn_identity ob,mul_assoc]
  have large : 3≤c-b := by
    obtain ⟨t,ht⟩ := div
    have low : 2≤t := by
      by_contra! small
      rcases (show t=0 ∨ t=1 by omega) with h|h <;> rw [h] at ht <;> simp only [mul_zero,mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left b low
    omega
  have part : F∣arnU c := by rw [eq];exact dvd_mul_left _ _
  have pos : 0<F := Nat.pos_of_dvd_of_pos (part.trans (arn_factor seed.odd)) (Nat.succ_pos _)
  have clean : ∀ s∈insert 2 S,¬s∣F := fun s m hit => arn_clean seed s m (hit.trans part)
  obtain ⟨sq,no⟩ := arn_squarefree D seed
  have paid := arn_quotient D pos clean (arn_cap seed.cap part)
    (fun hit => no (hit.trans part)) src base ob large
  have cap := seed.cap
  unfold arnForest at cap
  rw [eq] at cap sq
  unfold arnCost arnForest
  rw [eq,arn_sum D cap (Nat.coprime_of_squarefree_mul sq)]
  exact Nat.lt_add_of_pos_right paid

theorem arn_strict (D : Data n S) (seed : ArnSeed n S c) (base : 3≤b)
    (lt : b<c) (div : b∣c) : arnCost n S b<arnCost n S c := by
  obtain ⟨F,eq⟩ := arn_div seed.odd div
  exact arn_cost_split D seed base lt div eq

#print axioms arn_cost_split
#print axioms arn_strict

end FiveSeedForest
