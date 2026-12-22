import GorseOffset

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gorse_error (H : GingerRecord e d j h u g m q k)
    (small : A≤127) :
    2*(A*(q+2^((u+3)/2)+8))<2^u := by
  have cap := H.cap
  have dist := H.dist
  have scale := H.scale
  have far := H.far
  have upper := H.upper
  have qb := Nat.pow_le_pow_right (by decide : 0<2) (show m+8≤u by omega)
  have vb := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2+18≤u by omega)
  have bb := Nat.pow_le_pow_right (by decide : 0<2) far
  rw [pow_add] at qb vb
  have bound := Nat.mul_le_mul_right (q+2^((u+3)/2)+8) small
  omega

theorem gorse_close (H : GingerRecord e d j h u g m q k)
    (small : A≤127) (rep : A*e=2^a+c) (low : c*k<5*A) :
    2*(A*2^u)<2*(k*2^a)+2^u ∧ 2*(k*2^a)<2*(A*2^u)+2^u := by
  have err := gorse_error H small
  have id : A*(e*k)=k*2^a+c*k := by rw [←mul_assoc,rep,add_mul,mul_comm (2^a)]
  rcases H.witness.eq with ⟨_,eq⟩|⟨_,eq⟩
  · have aux := congrArg (fun t : ℕ => A*t) eq
    constructor <;> nlinarith only [aux,id,err,low,Nat.zero_le (c*k),Nat.zero_le A,
      Nat.zero_le (A*q),Nat.zero_le (A*2^((u+3)/2))]
  have aux := congrArg (fun t : ℕ => A*t) eq
  constructor <;> nlinarith only [aux,id,err,low,Nat.zero_le (c*k),Nat.zero_le A,
    Nat.zero_le (A*q),Nat.zero_le (A*2^((u+3)/2))]

#print axioms gorse_error
#print axioms gorse_close

end FiveSeedForest
