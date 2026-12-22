import SennaExpansion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ ξ η : ℤ} {f : ℕ → ℤ}

theorem senna_scale (big : 1<Q) (lp : 0<l) (sq : Q^(n+1)∣(2^l-1)^2)
    (mval : m=Nat.log 2 Q+1) (atime : a=m+r) :
    (3*n+3)*a≤6*l*(r+2) := by
  have high := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  have le := Nat.le_of_dvd (pow_pos (by omega : 0<2^l-1) 2) sq
  have top := (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : Q≠0)) (n+1)).trans
    (le.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2))
  rw [←pow_mul,←pow_mul] at top
  have step := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp top
  have pos : 1≤Nat.log 2 Q := Nat.le_log_of_pow_le (by decide) big
  have cost : a≤Nat.log 2 Q*(r+2) := by nlinarith
  nlinarith only [Nat.mul_le_mul_left (3*n+3) cost,Nat.mul_le_mul_right (r+2) step]

theorem senna_room (lp : 0<l) (time : w=s/2)
    (cost : (3*n+3)*a≤6*l*(r+2))
    (no : (n+1)*w<n*w+(3*n+3)*a+1+226*l+3) :
    s≤l*(12*r+484) := by
  have le : s≤2*w+1 := by omega
  rw [add_mul,one_mul] at no
  nlinarith only [le,cost,no,lp]

#print axioms senna_scale
#print axioms senna_room

end FiveSeedForest
