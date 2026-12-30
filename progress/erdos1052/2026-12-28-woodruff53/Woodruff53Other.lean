import Woodruff53Unique

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {e z r Q : ℕ}

/-- For either spare label, two to an odd power is never minus
four. The common period 104 covers both moduli. -/
theorem wdr_period (label : z = 17 ∨ z = 53) (odd : Odd e) : ¬z ∣ 2^e+4 := by
  have step : 2^104 ≡ 1 [MOD z] := by rcases label with rfl | rfl <;> decide +kernel
  have test : ∀ i ∈ List.range 104, i % 2 = 1 → ¬z ∣ 2^i+4 := by
    rcases label with rfl | rfl <;> decide +kernel
  have eq := ((step.pow (e/104)).mul_right (2^(e%104))).add_right 4
  rw [←pow_mul, ←pow_add, Nat.div_add_mod, one_pow, one_mul] at eq
  have residue := Nat.odd_iff.mp odd
  intro dv
  apply test (e%104) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega)
  exact Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))

/-- Some other root differs from one modulo the spent label.
Otherwise the whole quotient would be minus one there. -/
theorem wdr_other (sq : Squarefree Q) (odd : Odd e) (idn : 2^e+1 = 3*Q)
    (rm : r ∈ Q.primeFactors) (label : z = 17 ∨ z = 53) (dv : z ∣ r+1) :
    ∃ u ∈ Q.primeFactors, u ≠ r ∧ ¬(u ≡ 1 [MOD z]) := by
  by_contra! no
  have same : ∀ p ∈ Q.primeFactors.erase r, p ≡ 1 [MOD z] := by
    intro p pm
    obtain ⟨ne, hit⟩ := mem_erase.mp pm
    exact no p hit ne
  have eq := (wdr_prod same).mul_left r
  rw [mul_prod_erase _ (fun p : ℕ => p) rm, Nat.prod_primeFactors_of_squarefree sq, mul_one] at eq
  have hit := Nat.modEq_zero_iff_dvd.mp ((eq.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dv))
  apply wdr_period label odd
  rw [show 2^e+4 = 3*(Q+1) by omega]
  exact dvd_mul_of_dvd_right hit _

#print axioms wdr_period
#print axioms wdr_other

end FiveSeedForest
