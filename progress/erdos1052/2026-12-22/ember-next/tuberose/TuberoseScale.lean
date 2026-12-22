import SalviaLimit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ ξ η : ℤ} {f : ℕ → ℤ}

theorem tuberose_scale (big : 1<Q) (lp : 0<l) (cube : Q^(n+1)∣(2^l-1)^3)
    (mval : m=Nat.log 2 Q+1) (atime : a=m+r) :
    (3*n+3)*a≤9*l*(r+2) := by
  have high := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  have le := Nat.le_of_dvd (pow_pos (by omega : 0<2^l-1) 3) cube
  have top := (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : Q≠0)) (n+1)).trans
    (le.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 3))
  rw [←pow_mul,←pow_mul] at top
  have step := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp top
  have pos : 1≤Nat.log 2 Q := Nat.le_log_of_pow_le (by decide) big
  have cost : a≤Nat.log 2 Q*(r+2) := by nlinarith
  nlinarith only [Nat.mul_le_mul_left (3*n+3) cost,Nat.mul_le_mul_right (r+2) step]

theorem tuberose_room (lp : 0<l) (hp : 10≤H) (time : s=2*w/H)
    (cost : (3*n+3)*(L+5)≤9*l*(r+7))
    (no : (n+1)*w<n*w+(3*n+3)*((L+5)*H)+1+2^26*l+12) :
    s≤l*(18*r+13500000) := by
  have sh : s*H≤2*w := by rw [time];exact Nat.div_mul_le_self _ _
  rw [add_mul,one_mul,←mul_assoc (3*n+3),show (2:ℕ)^26=67108864 by decide] at no
  apply Nat.le_of_mul_le_mul_right _ (show 0<H by omega)
  nlinarith only [sh,no,Nat.mul_le_mul_right H cost,Nat.mul_le_mul_left l hp,lp]

#print axioms tuberose_scale
#print axioms tuberose_room

end FiveSeedForest
