import SalviaProgression

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {f : ℕ → ℕ} {ξ : ℤ} {J : ℕ}

theorem salvia_distinct (odd : Odd D) (unit : Odd b)
    (xbit : D*x+(A+i*(2^v*b)) ≡ 0 [MOD 2^(v+12)])
    (ybit : D*y+(A+j*(2^v*b)) ≡ 0 [MOD 2^(v+12)])
    (same : x/2^v%4096=y/2^v%4096) : i ≡ j [MOD 4096] := by
  have md := xbit.trans ybit.symm
  have low := md.of_dvd (pow_dvd_pow 2 (by omega : v≤v+12))
  have lo : ∀ k : ℕ, A+k*(2^v*b) ≡ A [MOD 2^v] := fun k =>
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) k)
  have eq : D*x ≡ D*y [MOD 2^v] := Nat.ModEq.add_right_cancel' A
    (((lo i).symm.add_left _).trans (low.trans ((lo j).add_left _)))
  have rem : x%2^v=y%2^v :=
    Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right v).symm eq
  have total : x ≡ y [MOD 2^(v+12)] := by
    rw [Nat.ModEq,pow_add,show (2:ℕ)^12=4096 by decide,Nat.mod_mul,Nat.mod_mul,rem,same]
  have mul : i*(2^v*b) ≡ j*(2^v*b) [MOD 2^(v+12)] :=
    Nat.ModEq.add_left_cancel' A (Nat.ModEq.add_left_cancel' (D*y)
      (((total.mul_left D).symm.add_right _).trans md))
  rw [pow_add,mul_comm i,mul_comm j,mul_assoc,mul_assoc] at mul
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr unit).pow_right 12).symm
    (Nat.ModEq.mul_left_cancel' (by positivity : 2^v≠0) mul)

#print axioms salvia_distinct

end FiveSeedForest
