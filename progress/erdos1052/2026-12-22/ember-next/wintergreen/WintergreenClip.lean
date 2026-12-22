import WintergreenProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_log (low : x<2^k) (high : 2^k∣y) :
    Nat.log 2 (y+x)≤max k (Nat.log 2 y) := by
  by_cases zero : y+x=0
  · simp [zero]
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow zero
  apply winter_gap low high (pow_dvd_pow 2 (by omega))
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<2) y)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem winter_clip (b M y : ℕ) (below : b<M) :
    ∃c : ℕ,c≤7 ∧
      (2^b*(16*y+15))%2^M=(2^(b+4)*y)%2^M+2^b*(2*c+1) ∧
      2^(b+4)∣(2^(b+4)*y)%2^M := by
  have id : 2^b*(16*y+15)=2^(b+4)*y+2^b*15 := by rw [pow_add];ring
  by_cases full : b+4≤M
  · have dv := pow_dvd_pow 2 full
    have high : 2^(b+4)∣(2^(b+4)*y)%2^M := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ dv,Nat.mul_mod_right]
    have cap : 2^b*15<2^(b+4) := by
      rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    have sm := winter_gap cap high dv (Nat.mod_lt _ (by positivity))
    refine ⟨7,le_refl _,?_,high⟩
    rw [id,←Nat.mod_add_mod,Nat.mod_eq_of_lt sm]
  have high := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : M≤b+4)) y)
  let z := 15%2^(M-b)
  have odd : z%2=1 := by
    unfold z;rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : M-b≠0))]
  have le : z≤15 := Nat.mod_le _ _
  refine ⟨z/2,by omega,?_,by rw [high];exact dvd_zero _⟩
  rw [id,Nat.add_mod,high,zero_add,Nat.mod_mod,zero_add,
    show 2*(z/2)+1=z by omega]
  unfold z
  have pw : 2^M=2^b*2^(M-b) := by rw [←pow_add,show b+(M-b)=M by omega]
  rw [pw,Nat.mul_mod_mul_left]

#print axioms winter_log
#print axioms winter_clip

end FiveSeedForest
