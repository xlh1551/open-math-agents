import SpireaIsolate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spirea_modulo (odd : Odd t) (eq : Y+a=(a^2+2^t)*2^w) : ¬3∣2^w*Y := by
  have nt : ¬3∣2^w := fun dv => (by decide : ¬3∣(2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow dv)
  have two : 2^t%3=2 := by
    obtain ⟨k,rfl⟩ := odd
    have op := (show 2^2 ≡ 1 [MOD 3] by decide).pow k
    rw [←pow_mul,one_pow] at op
    exact (show 2^(2*k+1) ≡ 2 [MOD 3] by
      rw [pow_succ]
      simpa only [one_mul] using op.mul_right 2)
  intro dv
  have yd := (Nat.prime_three.dvd_mul.mp dv).resolve_left nt
  have red := congrArg (· % 3) eq
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd yd,zero_add,Nat.mod_mod,
    Nat.mul_mod,Nat.add_mod,two,Nat.pow_mod] at red
  have small := Nat.mod_lt a (by decide : 0<3)
  interval_cases a%3 <;> norm_num at red
  omega

#print axioms spirea_modulo

end FiveSeedForest
