import WaterlilyPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem waterlily_error (low : C≤2^(j-h)) (hi : D<2*2^(j-h))
    (upper : q<2^m) (room : 5*m+8<h) (hj : h≤j) (time : v≤2*m+3) :
    (2^v)^2*(C+q*D)<2^j := by
  have a : C+q*D≤(2*q+1)*2^(j-h) := by
    nlinarith only [low,Nat.mul_le_mul_left q hi.le]
  have b : 2*q+1≤2^(m+2) := by rw [pow_add];omega
  apply (Nat.mul_le_mul_left ((2^v)^2) (a.trans (Nat.mul_le_mul_right _ b))).trans_lt
  rw [←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem waterlily_room (bad : PoppyBad e d)
    (scale : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4) :
    2≤m ∧ 5*m+8<bayHeight d ∧ 2*m+3≤bayWidth d-bayHeight d ∧
    elmDistance e (2*bayWidth d)≤bayWidth d-bayHeight d := by
  obtain ⟨_,_,big,width,fail,_⟩ := quill_facts bad
  have growth := (nerine_growth (show 361≤e by omega)).2
  obtain ⟨n,S,D,free,rfl,lt⟩ := bad
  have gp := ((gardenia_data D free).resolve_left lt.not_ge).2.2.2.2.1
  unfold elmDistance at *
  omega

#print axioms waterlily_error
#print axioms waterlily_room

end FiveSeedForest
