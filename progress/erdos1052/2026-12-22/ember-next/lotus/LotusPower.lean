import LotusLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def lotusPow (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i+1, k =>
    let t := lotusPow a n i (k/2)
    (t*t*(if k%2=0 then 1 else a))%n

theorem lotus_pow (a n : ℕ) (low : k<2^i) :
    lotusPow a n i k ≡ a^k [MOD n] := by
  induction i generalizing k with
  | zero =>
    rw [pow_zero] at low
    rw [show k=0 by omega,lotusPow,pow_zero]
  | succ i ih =>
    rw [pow_succ] at low
    have l := ih (k:=k/2) (by omega)
    rw [lotusPow]
    apply (Nat.mod_modEq _ _).trans
    by_cases z : k%2=0
    · rw [if_pos z,mul_one]
      simpa only [←pow_add,show k/2+k/2=k by omega] using l.mul l
    · rw [if_neg z]
      have ll := (l.mul l).mul_right a
      rw [←pow_add,←pow_succ,show k/2+k/2+1=k by omega] at ll
      exact ll

#print axioms lotus_pow

end FiveSeedForest
