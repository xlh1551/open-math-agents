import YellowwoodTop

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_variation (one : YellowTop b t z q) (two : YellowTop b t z p) :
    q<p+2^b+2 := by
  rcases one with ⟨_,cap⟩|⟨ht,V,word,le,_,hi⟩
  · omega
  rcases two with ⟨_,_⟩|⟨_,U,other,lt,lo,_⟩
  · omega
  have eq : V/2^b=U/2^b := by omega
  have step : V<U+2^b := by
    have id := Nat.div_add_mod V (2^b)
    rw [eq] at id
    have := Nat.div_add_mod U (2^b)
    have := Nat.mod_lt V (by positivity : 0<2^b)
    omega
  have bound : V^2≤U^2+4*2^(b+t)*2^b := by
    by_cases small : V≤U
    · exact (Nat.pow_le_pow_left small 2).trans (Nat.le_add_right _ _)
    have h := Nat.mul_le_mul_left (V+U) step.le
    have h' := Nat.mul_le_mul_right (2^b) (show V+U≤4*2^(b+t) by omega)
    nlinarith only [h,h']
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤4*2^(b+t))
  nlinarith only [bound,hi,lo]

#print axioms yellow_variation

end FiveSeedForest
