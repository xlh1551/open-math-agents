import BouvardiaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




theorem bov_Uwindow {A K F : ℕ} (lo : 8192≤A) (kp : 0<K)
    (eq : A*K+1=(A+1)*F) : 8191*K≤8192*F ∧ 8192*F≤8193*K := by
  have small : F≤K := by
    by_contra! bad
    nlinarith only [eq,kp,Nat.mul_le_mul_left A bad.le,bad]
  have step := Nat.mul_le_mul_right (K-F) lo
  rw [Nat.mul_sub,Nat.mul_sub] at step
  have left := Nat.mul_le_mul_left A small
  rw [add_mul,one_mul] at eq
  omega

theorem bov_nearU {a b F : ℕ} (base : 13≤a) (lt : a<b)
    (div : a∣b) (ob : Odd b) (eq : arnU b=arnU a*F) :
    8191*2^(b-a)≤8192*F ∧ 8192*F≤8193*2^(b-a) := by
  apply bov_Uwindow (A:=2^a) (Nat.pow_le_pow_right (by decide : 0<2) base) (by positivity)
  rw [←pow_add,Nat.add_sub_of_le lt.le,arn_identity ob,arn_identity (ob.of_dvd_nat div),eq,mul_assoc]

theorem bov_Hwindow {A B U K W R : ℕ} (lo : 8192≤A) (big : 2*A≤B)
    (wp : 2<W) (kp : 0<K)
    (left : A*U+1=(A+1)*W) (right : B*(U*K)+1=(B+1)*(W*R)) :
    K<R ∧ 8192*R≤8193*K := by
  have small : W≤U := by
    by_contra! bad
    nlinarith only [left,wp,Nat.mul_le_mul_left A bad.le]
  have next : W*R≤U*K := by
    by_contra! bad
    have pos : 0<U*K := Nat.mul_pos (by omega) kp
    nlinarith only [right,bad,pos,Nat.mul_le_mul_left B bad.le]
  have cut : (B+1)*W<B*U := by
    nlinarith only [left,wp,big,small]
  have gap : 8192*U≤8193*W := by
    nlinarith only [left,lo,small]
  constructor
  · by_contra! bad
    have below := Nat.mul_lt_mul_of_pos_right cut kp
    have above := Nat.mul_le_mul_left ((B+1)*W) bad
    nlinarith only [right,below,above]
  apply Nat.le_of_mul_le_mul_left _ (show 0<W by omega)
  nlinarith only [Nat.mul_le_mul_right K gap,next]

theorem bov_nearH {n a b F : ℕ} {S : Finset ℕ} (D : Data n S) (seed : BtoSeed n S b)
    (base : 13≤a) (lt : a<b) (div : a∣b) (eq : btoH b=btoH a*F) :
    8191*2^(4*(b-a))≤8192*F ∧ 8192*F≤8193*2^(4*(b-a)) := by
  have first := arn_restrict seed.child div
  have lo : 8192≤(2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0<2) base
  have big : 2*(2:ℕ)^a≤2^b := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0<2) lt
  have pos : 0<btoH a := Nat.pos_of_dvd_of_pos (bto_factor D first) (Nat.succ_pos _)
  suffices bound : 2^(4*(b-a))<F ∧ 8192*F≤8193*2^(4*(b-a)) from ⟨by omega,bound.2⟩
  apply bov_Hwindow (U:=2^(4*a)) (W:=11*btoH a) lo big (by omega) (by positivity)
  · rw [←pow_add,show a+4*a=5*a by omega,bto_form D first]
  rw [←pow_add,←pow_add,show b+(4*a+4*(b-a))=5*b by omega,bto_form D seed.child,
    eq,mul_assoc 11]

#print axioms bov_Uwindow
#print axioms bov_nearU
#print axioms bov_Hwindow
#print axioms bov_nearH

end FiveSeedForest
