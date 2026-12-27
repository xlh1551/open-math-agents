import BartoniaCapacity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b : ℕ} {S : Finset ℕ}

-- The normalized complementary quotient increases with the index.
-- For a≥3 its growth factor stays strictly below 8/7.
theorem bto_window {A B U K W R : ℕ} (lo : 8≤A) (big : 2*A≤B)
    (wp : 2<W) (kp : 0<K)
    (left : A*U+1=(A+1)*W) (right : B*(U*K)+1=(B+1)*(W*R)) :
    K<R ∧ 8*R≤9*K := by
  have small : W≤U := by
    by_contra! bad
    nlinarith only [left,wp,Nat.mul_le_mul_left A bad.le]
  have next : W*R≤U*K := by
    by_contra! bad
    have pos : 0<U*K := Nat.mul_pos (by omega) kp
    nlinarith only [right,bad,pos,Nat.mul_le_mul_left B bad.le]
  have cut : (B+1)*W<B*U := by
    nlinarith only [left,wp,big,small]
  have gap : 8*U≤9*W := by
    nlinarith only [left,lo,small]
  constructor
  · by_contra! bad
    have below := Nat.mul_lt_mul_of_pos_right cut kp
    have above := Nat.mul_le_mul_left ((B+1)*W) bad
    nlinarith only [right,below,above]
  apply Nat.le_of_mul_le_mul_left _ (show 0<W by omega)
  nlinarith only [Nat.mul_le_mul_right K gap,next]

theorem bto_ratio {R : ℕ} (D : Data n S) (seed : BtoSeed n S b)
    (base : 3≤a) (lt : a<b) (div : a∣b) (eq : btoH b=btoH a*R) :
    2^(4*(b-a))<R ∧ 8*R≤9*2^(4*(b-a)) := by
  have first := arn_restrict seed.child div
  have lo : 8≤(2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0<2) base
  have big : 2*(2:ℕ)^a≤2^b := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0<2) lt
  have pos : 0<btoH a := Nat.pos_of_dvd_of_pos (bto_factor D first) (Nat.succ_pos _)
  apply bto_window (U:=2^(4*a)) (W:=11*btoH a) lo big (by omega) (by positivity)
  · rw [←pow_add,show a+4*a=5*a by omega,bto_form D first]
  rw [←pow_add,←pow_add,show b+(4*a+4*(b-a))=5*b by omega,bto_form D seed.child,
    eq,mul_assoc 11]

#print axioms bto_window
#print axioms bto_ratio

end FiveSeedForest
