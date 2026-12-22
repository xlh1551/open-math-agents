import WintergreenPiece

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_isolate (bad : PoppyBad e d)
    (bit : d-1=P+2^b*(15+2^13*X)) (low : P<2^a) (gap : a+9≤b) : False := by
  let C := 15+2^13*X
  have eq : (d-1)/2^a=2^(b-a)*C := by
    have pw : 2^b=2^a*2^(b-a) := by rw [←pow_add,show a+(b-a)=b by omega]
    rw [bit,pw,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt low,zero_add]
  have div := ursinia_eleven bad eq (dvd_mul_of_dvd_left
    (pow_dvd_pow 2 (by omega)) _)
  have kill : 11∣C := by
    rcases (by decide : Nat.Prime 11).dvd_mul.mp div with tw|hit
    · have h := (by decide : Nat.Prime 11).dvd_of_dvd_pow tw
      omega
    exact hit
  have prev := low.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show a≤b by omega))
  have cut : (d-1)/2^(b+4)=2^9*X := by
    rw [bit,pow_add 2 b 4,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt prev,zero_add]
    norm_num
    omega
  have out := ursinia_eleven bad cut (dvd_mul_right _ _)
  unfold C at kill
  norm_num at kill out
  omega

#print axioms winter_isolate

end FiveSeedForest
