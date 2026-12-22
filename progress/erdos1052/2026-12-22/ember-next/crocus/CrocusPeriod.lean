import CrocusFailure

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- Starting at bit a (the units digit is bit zero), bits p places apart
agree whenever both lie within the v-bit segment. -/
def CrocusPeriodic (x a v p : ℕ) : Prop :=
  ∀ t : ℕ, t+p<v → x.testBit (a+t)=x.testBit (a+t+p)

theorem crocus_bits (per : CrocusPeriodic x a v p) :
    (x/2^a/2^p) ≡ x/2^a [MOD 2^(v-p)] := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases ht : t<v-p
  · rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,
      show t+p+a=a+t+p by omega,show t+a=a+t by omega,per t (by omega)]
  simp [ht]

theorem crocus_div (per : CrocusPeriodic x a v p) :
    (2:ℤ)^(a+v) ∣ ((2:ℤ)^p-1)*x-
      ((2^p-1)*(x%2^a:ℕ)-2^a*(x/2^a%2^p:ℕ) : ℤ) := by
  let y := x/2^a
  have hit := Nat.modEq_iff_dvd.mp (crocus_bits per)
  push_cast at hit
  change (2:ℤ)^(v-p) ∣ (y:ℤ)-(y/2^p:ℕ) at hit
  have ea : ((x%2^a:ℕ):ℤ)+2^a*y=x := by exact_mod_cast Nat.mod_add_div x (2^a)
  have ep : ((y%2^p:ℕ):ℤ)+2^p*(y/2^p:ℕ)=y := by exact_mod_cast Nat.mod_add_div y (2^p)
  have id : ((2:ℤ)^p-1)*x-((2^p-1)*(x%2^a:ℕ)-2^a*(y%2^p:ℕ) : ℤ)=
      2^(a+p)*((y:ℤ)-(y/2^p:ℕ)) := by
    rw [pow_add]
    linear_combination -(2^p-1)*ea + (2^a)*ep
  rw [id]
  apply (pow_dvd_pow (2:ℤ) (by omega : a+v≤a+p+(v-p))).trans
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) hit

#print axioms crocus_bits
#print axioms crocus_div

end FiveSeedForest
