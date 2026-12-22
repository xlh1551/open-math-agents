import ElderFinite

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem elder_even (legal : Ivy z) (ev : z/2^i%2=0) : 15∣z/2^i := by
  have a := nerine_prefix legal i
  have b := nerine_prefix legal (i+1)
  rw [pow_succ,←Nat.div_div_eq_div_mul] at b
  omega

theorem elder_multiple (legal : Ivy z) (pw : S=2^i) (eq : z=L+S*V)
    (lt : L<S) (ev : V%2=0) : 15∣V := by
  subst S
  have div : z/2^i=V := by
    rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]
  have hit := elder_even legal (i := i) (by rwa [div])
  rwa [div] at hit

theorem elder_blocks (legal : Ivy z) (pc : C=2^(i+1)) (pb : b=2^x) (ps : S=2^y)
    (lo : 2*L<C) (la : a<b) (ln : N<S) (ev : N%2=0)
    (eq : z=L+C*(a+b*(N+S*(2*Y)))) : 15∣a ∧ 15∣N := by
  have small : L<2^i := by rw [pow_succ] at pc;omega
  have h₁ : 15∣2*(a+b*(N+S*(2*Y))) := by
    apply elder_multiple legal (S := 2^i) rfl _ small (by omega)
    rw [eq,pc,pow_succ,mul_assoc]
  have low : L+C*a<C*b := by
    have bd := Nat.mul_le_mul_left C (show a+1≤b by omega)
    rw [mul_add,mul_one] at bd
    omega
  have h₂ : 15∣N+S*(2*Y) := by
    refine elder_multiple legal (i := i+1+x) (by rw [pow_add,pc,pb]) ?_ low ?_
    · rw [eq];ring
    · rw [mul_left_comm];omega
  have sm : L+C*a+C*b*N<C*b*S := by
    have bd := Nat.mul_le_mul_left (C*b) (show N+1≤S by omega)
    rw [mul_add,mul_one] at bd
    omega
  have h₃ : 15∣2*Y := by
    refine elder_multiple legal (i := i+1+x+y) (by rw [pow_add,pow_add,pc,pb,ps]) ?_ sm ?_
    · rw [eq];ring
    · omega
  have := dvd_mul_of_dvd_right h₂ b
  have := dvd_mul_of_dvd_right h₃ S
  omega

#print axioms elder_even
#print axioms elder_multiple
#print axioms elder_blocks

end FiveSeedForest
