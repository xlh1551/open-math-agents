import HibiscusEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_large (ha : h≤a+1) (odd : u%2=1)
    (pair : 3*h≤a+u+4) (loss : 2*(a+1-h)*(4*a+u)+a*u≤4*a^2)
    (four : a<u → u<2*a → a≤4*(a+2-h))
    (five : 2*a<u → u≤3*a → a<5*(a+2-h))
    (six : 3*a<u → a≤6*(a+2-h)) (high : 44<a) :
    a<u ∧ 2*(u-a)≤a := by
  let S := a+1-h
  have link : a+2-h=S+1 := by unfold S;omega
  have lim : 2*S*(4*a+u)+a*u≤4*a^2 := loss
  have pos : 0<a := by omega
  have left : a<u := by
    by_contra! no
    have rel : 2*a≤u+1+3*S := by unfold S;omega
    have le : a^2≤10*a := by
      nlinarith only [Nat.mul_le_mul_right (2*(4*a+u)) rel,lim,no,
        Nat.mul_le_mul_left a no,Nat.mul_le_mul_left u no]
    rw [sq] at le
    have := Nat.le_of_mul_le_mul_right le pos
    omega
  refine ⟨left,?_⟩
  by_contra! bad
  rcases lt_or_ge u (2*a) with first|later
  · have l := four left first
    have mid : 3*a≤2*u := by omega
    have size : 22*S≤5*a := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [lim,Nat.mul_le_mul_left a mid,Nat.mul_le_mul_left S mid]
    omega
  rcases le_or_gt u (3*a) with second|third
  · have l := five (by omega) second
    have size : 6*S≤a := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [lim,Nat.mul_le_mul_left a later,Nat.mul_le_mul_left S later]
    omega
  have l := six third
  have size : 14*S≤a := by
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [lim,Nat.mul_le_mul_left a third.le,Nat.mul_le_mul_left S third.le]
  omega

theorem hibiscus_small (ap : 2≤a) (ha : h≤a+1) (au : a<u) (near : 2*(u-a)≤a)
    (loss : 2*(a+1-h)*(4*a+u)+a*u≤4*a^2)
    (lower : 4*a≤2*(u-a)+13*(a+2-h)+1) : a≤308 := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le au.le
  have sub : u-a=r := by omega
  rw [sub] at near lower
  have lim : 2*(a+2-h)*(5*a+r)≤a*(3*a-r)+2*(5*a+r) := by
    rw [show a+2-h=a+1-h+1 by omega,show 5*a+r=4*a+u by omega]
    have link : 3*a-r+u=4*a := by omega
    nlinarith only [loss,congrArg (fun x => a*x) link]
  exact hibiscus_limit (by omega) near lim lower

#print axioms hibiscus_large
#print axioms hibiscus_small

end FiveSeedForest
