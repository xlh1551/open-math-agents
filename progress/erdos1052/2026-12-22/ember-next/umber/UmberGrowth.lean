import UmberCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umber_growth (base : 32≤r) : 128*16*25*(r+1)^3≤2^r := by
  induction r,base using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h := Nat.pow_le_pow_left (show 4*(r+1+1)≤5*(r+1) by omega) 3
    rw [mul_pow 4,mul_pow 5] at h
    rw [pow_succ 2 r]
    omega

theorem umber_cutoff (high : 160≤t) (eq : b=t/5+1) (low : 2^t≤N) :
    b*t*(128*(2^b)^4*t)≤N := by
  let r := t/5
  have lower : 32≤r := by unfold r;omega
  have scale : b=r+1 := eq
  have upper : t≤5*(r+1) := by unfold r;omega
  have x : (2^b)^4=16*2^(4*r) := by
    rw [←pow_mul,show b*4=4+4*r by omega,pow_add]
    rfl
  rw [x]
  calc
    _ ≤ b*(5*(r+1))*(128*(16*2^(4*r))*(5*(r+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ upper) (Nat.mul_le_mul_left _ upper)
    _ = 128*16*25*(r+1)^3*2^(4*r) := by rw [scale];ring
    _ ≤ 2^r*2^(4*r) := Nat.mul_le_mul_right _ (umber_growth lower)
    _ ≤ 2^t := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold r;omega)
    _ ≤ N := low

#print axioms umber_growth
#print axioms umber_cutoff

end FiveSeedForest
