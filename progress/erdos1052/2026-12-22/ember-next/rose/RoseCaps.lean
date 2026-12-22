import RoseInitial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rose_scale (near : D*2^h≤2^j) (bd : 2^j*q<2*2^u*D^2) :
    q*2^(2*h)<2^(j+u+1) := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^j))
  calc
    2^j*(q*2^(2*h))=2^j*q*(2^h)^2 := by rw [mul_comm 2 h,pow_mul,mul_assoc]
    _ < 2*2^u*D^2*(2^h)^2 := Nat.mul_lt_mul_of_pos_right bd (by positivity)
    _ = 2*2^u*(D*2^h)^2 := by rw [mul_pow,mul_assoc]
    _ ≤ 2*2^u*(2^j)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left near 2)
    _ = 2^j*2^(j+u+1) := by
      rw [←pow_succ',←pow_mul,←pow_add,←pow_add];congr 1;omega

theorem rose_close (near : D*2^h≤2^j) (high : 2≤h) : 4*D≤2^j := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) high)).trans near

theorem rose_low_cap (two : 2^u*elmDistance f (2^a)^2+1=f*q)
    (near : elmDistance f (2^a)*2^h≤2^a) (high : 2≤h) (big : 3<f*q) :
    q*2^(2*h)<2^(a+u+1) := by
  have lo : 3*2^a≤4*f := by
    have c := rose_close near high
    unfold elmDistance at c
    omega
  apply rose_scale near
  nlinarith only [two,big,Nat.mul_le_mul_right q lo]

theorem rose_up_cap (od : E%2=1) (big : 3≤E)
    (low : 3*E≤d) (high : T≤d+E)
    (off : B≤E+q) (eq : E^2+B=d*q) : T*q<2*E^2 ∧ q<E := by
  have qbd : 2*q<E := by
    by_contra! hv
    have strict : E+1≤2*q := by omega
    have x := Nat.mul_le_mul_left E strict
    have y := Nat.mul_le_mul_right q low
    have z := Nat.mul_le_mul_right q big
    nlinarith only [x,y,z,off,eq,big]
  have x := Nat.mul_le_mul_right q high
  have y := Nat.mul_le_mul_left E (show 2*q+1≤E by omega)
  have z := Nat.mul_le_mul_left E big
  exact ⟨by nlinarith only [x,y,z,off,eq,qbd,big],by omega⟩

theorem rose_transfer (lt : a<c) (ex : d+2^(c-a)*f=2*2^c+q)
    (small : q<elmDistance d (2^c)) (near : elmDistance d (2^c)*2^h≤2^c) :
    elmDistance f (2^a)*2^h<2^(a+1) := by
  have base : 2^(c-a)*2^a=2^c := by rw [←pow_add,Nat.sub_add_cancel lt.le]
  have bd : 2^(c-a)*elmDistance f (2^a)<2*elmDistance d (2^c) := by
    unfold elmDistance at small ⊢
    rw [mul_add,Nat.mul_sub,Nat.mul_sub,base]
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(c-a)))
  rw [←mul_assoc,pow_succ,←mul_assoc,base]
  exact (Nat.mul_lt_mul_of_pos_right bd (show 0<2^h by positivity)).trans_le
    (by rw [mul_assoc,mul_comm (2^c)];exact Nat.mul_le_mul_left _ near)

#print axioms rose_scale
#print axioms rose_close
#print axioms rose_low_cap
#print axioms rose_up_cap
#print axioms rose_transfer

end FiveSeedForest
