import YarrowCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def yarrowLow (u q T : ℕ) := 2^u*T^2+q*T+1

def yarrowRest (u b C q T : ℕ) := 2^b*((2*2^u*T+q)*C)+yarrowLow u q T

theorem yarrow_low (pos : 0<T) (cap : T<2^(a+1)) (small : 2*q≤2^u) :
    yarrowLow u q T<2^(u+2*a+2) := by
  have bp : 0<2^u := by positivity
  calc
    _ < 2^u*(T+1)^2 := by
      unfold yarrowLow
      nlinarith only [bp,Nat.mul_le_mul_right T small,Nat.mul_pos bp pos]
    _ ≤ 2^u*(2^(a+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)
    _ = _ := by rw [←pow_mul,←pow_add];congr 1;omega

theorem yarrow_rest (eq : D=2^b*C+T) (pos : 0<T) (cap : T<2^(a+1))
    (small : 2*q≤2^u) (limit : D≤2^(l+1)) :
    yarrowRest u b C q T<2^(u+l+a+3) := by
  have dp : 0<D := by omega
  have bp : 0<2^u := by positivity
  calc
    _ < 2^u*2*D*(T+1) := by
      have t : yarrowRest u b C q T+2^u*T^2=2^u*2*D*T+q*D+1 := by
        unfold yarrowRest yarrowLow
        rw [eq];ring
      nlinarith only [t,Nat.mul_le_mul_right D small,Nat.mul_pos bp dp,Nat.zero_le (2^u*T^2)]
    _ ≤ 2^u*2*2^(l+1)*2^(a+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ limit) cap
    _ = _ := by rw [←pow_succ,←pow_add,←pow_add];congr 1;omega

theorem yarrow_split (H : PeonyLower e d j h u q)
    (eq : 2^j-d=2^b*C+T) :
    2^(u+2*b)*C^2+yarrowRest u b C q T=q*2^j := by
  have first := H.first
  rw [eq] at first
  have mul := congrArg (fun i : ℕ => q*i) (show 2^b*C+T+d=2^j by have := H.below;omega)
  unfold yarrowRest yarrowLow
  rw [pow_add,mul_comm 2 b,pow_mul]
  nlinarith only [first,mul]

#print axioms yarrow_low
#print axioms yarrow_rest
#print axioms yarrow_split

end FiveSeedForest
