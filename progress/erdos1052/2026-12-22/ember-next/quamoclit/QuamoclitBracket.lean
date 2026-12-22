import PansyBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qm_dist (q u : ℕ) : (q+u)^2=4*q*u+(elmDistance q u)^2 := by
  unfold elmDistance
  rcases le_total q u with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    have eq : q+(u-q)=u := Nat.add_sub_of_le h
    nlinarith only [congrArg (fun x : ℕ => x^2) eq,congrArg (q*·) eq]
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  have eq : u+(q-u)=q := Nat.add_sub_of_le h
  nlinarith only [congrArg (fun x : ℕ => x^2) eq,congrArg (u*·) eq]

theorem qm_bracket (kp : 2≤k) (zp : 0<z) (eq : H^2=X+z^2)
    (near : k*z^2<2*H) (lo : a<k*H) (hi : k*H≤b) :
    a^2<k^2*X ∧ k^2*X<b^2 := by
  have left := Nat.mul_le_mul_left k (show k*z^2+1≤2*H by omega)
  have id := congrArg (k^2*·) eq
  have step : a^2+2*(k*H)≤(k*H)^2+1 := by
    have cut : k*H-1+1=k*H := by omega
    have neg := Nat.pow_le_pow_left (show a≤k*H-1 by omega) 2
    nlinarith only [neg,cut,congrArg (fun x : ℕ => x^2) cut]
  constructor
  · nlinarith only [step,left,id,kp]
  have pos : 0<k^2*z^2 := by positivity
  nlinarith only [id,pos,Nat.pow_le_pow_left hi 2]

#print axioms qm_dist
#print axioms qm_bracket

end FiveSeedForest
