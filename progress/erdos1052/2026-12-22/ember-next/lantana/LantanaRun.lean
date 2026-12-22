import KalmiaRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_cut (legal : Ivy z) (hit : z/2^i=2*v) : Ivy v := by
  induction legal generalizing i with
  | zero =>
    rw [Nat.zero_div] at hit
    rw [show v=0 by omega]
    exact Ivy.zero
  | @even z L ih =>
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one] at hit
      rwa [show v=z by omega]
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,show 2*z/2=z by omega] at hit
      exact ih hit
  | @ones z L ih =>
    by_cases sm : i<4
    · interval_cases i <;> norm_num at hit <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt sm)
    rw [pow_add,←Nat.div_div_eq_div_mul,show (16*z+15)/2^4=z by omega] at hit
    exact ih hit

theorem lantana_ones (legal : Ivy v) (hit : v+1=2^l*(2*y+1)) : l%4=0 := by
  induction legal generalizing l with
  | zero =>
    cases l with
    | zero => rfl
    | succ l => rw [pow_succ',mul_assoc] at hit;omega
  | even _ _ =>
    cases l with
    | zero => rfl
    | succ l => rw [pow_succ',mul_assoc] at hit;omega
  | @ones z L ih =>
    by_cases sm : l<4
    · interval_cases l <;> norm_num at hit <;> omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt sm)
    rw [pow_add,mul_assoc] at hit
    have := ih (l:=k) (by omega)
    omega

theorem lantana_run (legal : Ivy z) (hit : z/2^i+2=2^(l+1)*(2*y+1)) : l%4=0 := by
  rw [pow_succ',mul_assoc] at hit
  have t : 0<2^l*(2*y+1) := by positivity
  have cut := lantana_cut (i:=i) (v:=2^l*(2*y+1)-1) legal (by omega)
  exact lantana_ones (y:=y) cut (by omega)

#print axioms lantana_cut
#print axioms lantana_ones
#print axioms lantana_run

end FiveSeedForest
