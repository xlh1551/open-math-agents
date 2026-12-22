import KaleQuotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kale_estimate_one (_hp : 0<H) (np : N<2*H) (vp : 65536≤V)
    (div : V*H^2=256*D) : N+1≤D := by
  have h2 : H≤H^2 := Nat.le_self_pow (by decide) H
  have := Nat.mul_le_mul_right (H^2) vp
  omega

theorem kale_estimate_two (hp : 0<H) (np : N<2*H) (bp : 65536≤B)
    (sm : 256*q<B) (div : B*H^3=256*D) : N^2*q+2*N+1≤5*D := by
  have a : H≤H^3 := Nat.le_self_pow (by decide) H
  have b : N^2≤4*H^3 := by
    have step : H^2≤H^3 := Nat.pow_le_pow_right hp (by decide)
    nlinarith only [step,Nat.pow_le_pow_left np.le 2]
  have tail := Nat.mul_le_mul_right (H^3) bp
  have core : 256*(N^2*q)≤4*(B*H^3) := by
    nlinarith only [Nat.mul_le_mul b sm.le]
  omega

theorem kale_estimate_total (np' : 0<N) (bp : 65536≤B)
    (sm : 256*q<B) : N^2*q+2*N+1≤N^3*B := by
  have a : N≤N^3 := Nat.le_self_pow (by decide) N
  have b : N^2≤N^3 := Nat.pow_le_pow_right np' (by decide)
  have core : 256*(N^2*q)≤N^3*B := by nlinarith only [Nat.mul_le_mul b sm.le]
  have tail := Nat.mul_le_mul_left (N^3) bp
  omega

theorem kale_estimate_three (hp : 0<H) (np : N<2*H) (vp : 65536≤V)
    (vs : V≤B) (eq : V^2=8*B) (sm : 256*q<B) (div : B*V*H^4=256*D) :
    10*N^3*B+2*N^2*V*(N*(q+V)+1)≤17*D := by
  have a : N^3≤8*H^4 := by
    have step : H^3≤H^4 := Nat.pow_le_pow_right hp (by decide)
    nlinarith only [step,Nat.pow_le_pow_left np.le 3]
  have b : N^2≤4*H^4 := by
    have step : H^2≤H^4 := Nat.pow_le_pow_right hp (by decide)
    nlinarith only [step,Nat.pow_le_pow_left np.le 2]
  have core : 512*N^3*V*q≤16*(B*V*H^4) := by
    nlinarith only [Nat.mul_le_mul_right V (Nat.mul_le_mul a sm.le)]
  have aux : 20480*B+4096*V^2+2048*V≤B*V := by
    have := Nat.mul_le_mul_left B vp
    omega
  nlinarith only [core,Nat.mul_le_mul_right B a,Nat.mul_le_mul_right (V^2) a,
    Nat.mul_le_mul_right V b,Nat.mul_le_mul_right (H^4) aux,div]

#print axioms kale_estimate_one
#print axioms kale_estimate_two
#print axioms kale_estimate_total
#print axioms kale_estimate_three

end FiveSeedForest
