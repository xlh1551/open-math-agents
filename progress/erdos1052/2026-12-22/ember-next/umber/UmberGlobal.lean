import UmberPairs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

/-- A single exceptional set valid at every width and across all witnesses. -/
theorem umber_global (N : ℕ) :
    ∃ E : Finset ℕ, E⊆Icc 1 N ∧ Nat.log 2 N*E.card≤160*N ∧
      ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        e≤N → e∉E → 4*bayHeight d+Nat.log 2 e≤e+15 := by
  refine ⟨poppyExponents N 0 0,umber_support N,umber_exponents N,?_⟩
  intro n d S D free e le out
  exact poppy_outside D free le out (by simp)

theorem umber_zero (k : ℕ) :
    ∀ N≥2^(160*k), k*(poppyPairs N 0 0).card≤N := by
  intro N le
  have pos := lt_of_lt_of_le (show 0<2^(160*k) by positivity) le
  have lg := (Nat.le_log_iff_pow_le (by decide : 1<2) pos.ne').mpr le
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<160)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ lg).trans (umber_pairs N)

#print axioms umber_global
#print axioms umber_zero

end FiveSeedForest
