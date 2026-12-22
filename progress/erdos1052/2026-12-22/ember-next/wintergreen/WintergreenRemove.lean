import WintergreenBits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_remove (legal : Ivy z) (low : 2^y≤z)
    (drop : xyrisBits (z-2^y)<xyrisBits z) :
    xyrisBits (15*z-2^y)≤xyrisBits z+3 := by
  induction legal generalizing y with
  | zero =>
    have : 0<2^y := by positivity
    omega
  | @even z ok ih =>
    cases y with
    | zero =>
      rw [pow_zero] at low drop
      have up := xyris_succ (z-1)
      rw [show z-1+1=z by omega] at up
      rw [show 2*z-1=2*(z-1)+1 by omega,xyris_odd,xyris_even] at drop
      omega
    | succ y =>
      rw [pow_succ'] at low drop ⊢
      rw [←Nat.mul_sub,xyris_even,xyris_even] at drop
      rw [mul_left_comm 15,←Nat.mul_sub,xyris_even,xyris_even]
      exact ih (by omega) drop
  | @ones z ok ih =>
    rw [winter_four] at drop ⊢
    by_cases small : y<4
    · have le := Nat.pow_le_pow_right (by decide : 0<2) (show y≤3 by omega)
      have cut : 15*(16*z+15)-2^y=2^4*(15*z)+(225-2^y) := by
        norm_num at le ⊢
        omega
      rw [cut]
      apply (xyris_add _ _).trans
      rw [xyris_pow]
      have bd : xyrisBits (225-2^y)≤7 := winter_225.2 ⟨y,small⟩
      have := winter_mul ok
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤y)
    rw [pow_add,show (2:ℕ)^4=16 by decide] at low drop ⊢
    have le : 2^i≤z := by omega
    rw [show 16*z+15-16*2^i=16*(z-2^i)+15 by omega,winter_four] at drop
    rw [show 15*(16*z+15)-16*2^i=2^4*(15*z-2^i)+225 by norm_num;omega]
    apply (xyris_add _ _).trans
    rw [xyris_pow,winter_225.1]
    have := ih le (by omega)
    omega

#print axioms winter_remove

end FiveSeedForest
