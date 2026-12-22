import XylosmaDecompose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem xylosma_nested (legal : Ivy x)
    (pv : x/2^i=p) (tw : 2*W=2^l) (odd : z%2=1)
    (sum : p+1=4*W*Y+z^2) (top : p/(2*W)=2*Y) :
    Y%15=0 ∧ z^2 ≡ 1 [MOD 15] := by
  have zo : z^2%2=1 := by rw [sq,Nat.mul_mod,odd]
  have ev : p%2=0 := by rw [mul_assoc] at sum;omega
  have phase := waterlily_even legal pv ev
  have cut : x/2^(i+l)=2*Y := by
    rw [pow_add,←Nat.div_div_eq_div_mul,pv,←tw,top]
  have high := waterlily_even legal cut (by omega)
  have yy : Y%15=0 := by omega
  have prod : 4*W*Y%15=0 := by rw [Nat.mul_mod,yy,mul_zero];rfl
  exact ⟨yy,by rw [Nat.ModEq];omega⟩

theorem xylosma_phase (legal : Ivy x) (pv : x/2^i=p) (tw : 2*W=2^l)
    (odd : z%2=1) (sum : p+1=4*W*Y+z^2) (top : p/(2*W)=2*Y)
    (he : H ≡ 2 [MOD 15]) (eq : Y+2*W+z=H*(2*W)) :
    W+z ≡ 3*W [MOD 15] ∧ (2*W)^2 ≡ 1 [MOD 15] := by
  obtain ⟨yy,z2⟩ := xylosma_nested legal pv tw odd sum top
  have md := he.mul_right (2*W)
  rw [←eq,Nat.ModEq] at md
  have hit : z ≡ 2*W [MOD 15] := by rw [Nat.ModEq];omega
  exact ⟨by rw [Nat.ModEq];omega,(hit.symm.pow 2).trans z2⟩

#print axioms xylosma_nested
#print axioms xylosma_phase

end FiveSeedForest
