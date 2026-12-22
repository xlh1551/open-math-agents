import SweetpeaInverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sweetpea_two (odd : Odd u) : 2^u%3=2 := by
  obtain ⟨k,rfl⟩ := odd
  have md := (show 2^2 ≡ 1 [MOD 3] by decide).pow k
  rw [←pow_mul,one_pow] at md
  exact (show 2^(2*k+1) ≡ 2 [MOD 3] by rw [pow_succ];simpa only [one_mul] using md.mul_right 2)

theorem sweetpea_three (legal : Ivy (d-1)) (dp : 0<d) (odd : Odd u)
    (first : 2^u*D^2+1=d*q) : q%3=0 ∨ q%3=1 := by
  have dm : d%3=1 := by have := sorrel_three legal;omega
  have hit := congrArg (· % 3) first
  rw [Nat.add_mod,Nat.mul_mod,sweetpea_two odd,Nat.pow_mod,
    Nat.mul_mod d,dm,one_mul,Nat.mod_mod] at hit
  have := Nat.mod_lt D (by decide : 0<3)
  interval_cases D%3 <;> norm_num at hit <;> omega

theorem sweetpea_miss (aa : A%3=0 ∨ A%3=1) (qq : q%3=0 ∨ q%3=1) :
    A*(2+A*q)%3≠1 := by
  rw [Nat.mul_mod,Nat.add_mod,Nat.mul_mod A q]
  rcases aa with h|h <;> rcases qq with k|k <;> rw [h,k] <;> decide

#print axioms sweetpea_two
#print axioms sweetpea_three
#print axioms sweetpea_miss

end FiveSeedForest
