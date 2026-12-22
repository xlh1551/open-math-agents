import YellowwoodDyadic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_progression (pos : 0<D) (E : ℕ) (np : 0<N) (wide : b≤2*Nat.log 2 N) :
    (ylangSlice E D b N).card^162≤2^9700*D^45*N^155 := by
  let y := Nat.log 2 D+1
  let w := Nat.log 2 N+1
  have dy : D<2^y := Nat.lt_pow_succ_log_self (by decide) _
  have bound := yellow_dyadic pos dy (by unfold w;omega : b≤2*w) E
  have aux : (ylangIndices E D b w).card^162≤2^(9500+45*y)*(2^w)^155 := by
    rw [←pow_mul,←pow_add]
    exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have le : 2^y≤2*D := by
    unfold y
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 pos.ne')
  apply (ylang_length np aux).trans
  apply Nat.mul_le_mul_right
  calc
    _ = 2^9655*(2^y)^45 := by
      rw [←pow_mul,←pow_add,show 9500+45*y+155=9655+y*45 by omega]
    _ ≤ 2^9655*(2*D)^45 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by rw [mul_pow,←mul_assoc,←pow_add]

theorem yellow_interval (E : ℕ) (np : 0<N) :
    (ylangSlice E 1 (2*Nat.log 2 N) N).card^162≤2^9700*N^155 := by
  simpa only [one_pow,mul_one] using yellow_progression (by decide : 0<1) E np
    (le_refl (2*Nat.log 2 N))

theorem yellow_step_bound (pos : 0<D) (E : ℕ) (step : D^9≤N) :
    (ylangSlice E D (2*Nat.log 2 N) N).card^162≤2^9700*N^160 := by
  have np : 0<N := lt_of_lt_of_le (by positivity) step
  have pow := Nat.pow_le_pow_left step 5
  rw [←pow_mul] at pow
  apply (yellow_progression pos E np (le_refl _)).trans
  rw [mul_assoc,show N^160=N^5*N^155 by rw [←pow_add]]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pow)

#print axioms yellow_progression
#print axioms yellow_interval
#print axioms yellow_step_bound

end FiveSeedForest
