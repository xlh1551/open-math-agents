import UrsiniaWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem verbena_word (legal : Ivy x) (hit : x=z+2^n*X) (small : 2*z<2^n) : Ivy z := by
  induction legal generalizing n z with
  | zero =>
    rw [show z=0 by omega]
    exact Ivy.zero
  | @even y ok ih =>
    cases n with
    | zero =>
      rw [pow_zero] at small
      rw [show z=0 by omega]
      exact Ivy.zero
    | succ n =>
      rw [pow_succ',mul_assoc] at hit
      rw [pow_succ'] at small
      have cut := ih (n:=n) (z:=z/2) (by omega) (by omega)
      exact (show 2*(z/2)=z by omega) ▸ Ivy.even cut
  | @ones y ok ih =>
    by_cases tiny : n<4
    · interval_cases n <;> norm_num at hit small
      · rw [show z=0 by omega];exact Ivy.zero
      all_goals omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤n)
    rw [pow_add,show (2:ℕ)^4=16 by decide,mul_assoc] at hit
    rw [pow_add,show (2:ℕ)^4=16 by decide] at small
    have cut := ih (n:=k) (z:=z/16) (by omega) (by omega)
    exact (show 16*(z/16)+15=z by omega) ▸ Ivy.ones cut

#print axioms verbena_word

end FiveSeedForest
