import HelleboreApprox

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ib_small (gp : 3≤g) (slack : u*g<hbSlack e u g) (limit : hbSlack e u g≤B*u)
    (small : u≤2*g) : e<4*B := by
  have less : g<B := Nat.lt_of_mul_lt_mul_left (show u*g<u*B by nlinarith only [slack,limit])
  have aux : 3*e*g<12*B*g := by
    unfold hbSlack at limit
    have aux : (3*e+2*u)*g≤B*u+2*u^2 := by omega
    nlinarith only [aux,Nat.mul_le_mul_left B small,
      Nat.pow_le_pow_left small 2,Nat.mul_lt_mul_of_pos_right less (by omega : 0<g),Nat.zero_le (u*g)]
  have := Nat.lt_of_mul_lt_mul_right aux
  omega

theorem ib_code (gp : 3≤g) (large : 2*g<u) (slack : u*g<hbSlack e u g)
    (limit : hbSlack e u g≤B*u) (close : u*elmDistance (3*e) (k*u)<2*hbSlack e u g) :
    ∃ a b : ℕ, a<2*B ∧ b<4*B ∧ a+2*u=(k+2)*g ∧ k*u+b=3*e+2*B := by
  let D := hbSlack e u g
  let r := elmDistance (3*e) (k*u)
  have dp : 0<D := by unfold D;omega
  have eq : D+2*u^2=(3*e+2*u)*g := by unfold D;unfold hbSlack at slack ⊢;omega
  have le : u*r<2*D := close
  have small : r<2*B := Nat.lt_of_mul_lt_mul_left (show u*r<u*(2*B) by
    change D≤B*u at limit
    nlinarith only [le,limit])
  have tiny : r*g<D := by
    have mul := Nat.mul_lt_mul_of_pos_right le (by omega : 0<g)
    have comp := Nat.mul_lt_mul_of_pos_right large dp
    suffices h : u*(r*g)<u*D from Nat.lt_of_mul_lt_mul_left h
    nlinarith only [mul,comp]
  have one : 3*e≤k*u+r := by unfold r elmDistance;omega
  have two : k*u≤3*e+r := by unfold r elmDistance;omega
  have pos : 2*u<(k+2)*g := by
    suffices h : 2*u*u<(k+2)*g*u from Nat.lt_of_mul_lt_mul_right h
    nlinarith only [eq,tiny,Nat.mul_le_mul_right g one]
  have cap : (k+2)*g<2*B+2*u := by
    change D≤B*u at limit
    suffices h : (k+2)*g*u<(2*B+2*u)*u from Nat.lt_of_mul_lt_mul_right h
    nlinarith only [eq,tiny,limit,Nat.mul_le_mul_right g two]
  exact ⟨(k+2)*g-2*u,3*e+2*B-k*u,by omega,by omega,by omega,by omega⟩

#print axioms ib_small
#print axioms ib_code

end FiveSeedForest
