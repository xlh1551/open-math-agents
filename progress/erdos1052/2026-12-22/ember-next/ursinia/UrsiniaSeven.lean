import UrsiniaNibble

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_seven (bad : PoppyBad e d) (legal : Ivy (d-1))
    (bits : d-1=A-1+2^p*B) (gap : 2^9∣B)
    (lead : 2^p<2*A) (size : A≤2^p) (ap : 0<A) (high : 7≤p) :
    121*2^p<128*A := by
  have low : (d-1)/2^p=B := by
    rw [bits,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
  have dv := ursinia_eleven bad low gap
  have base := ursinia_nibble legal bits lead size ap (by omega)
    ((dvd_pow_self 2 (by decide : 9≠0)).trans gap)
  have factor : 2^p=2^(p-7)*128 := by
    rw [show (128:ℕ)=2^7 by decide,←pow_add,Nat.sub_add_cancel high]
  by_contra! small
  have top : (A-1)/2^(p-7)=120 := by
    have lower := (Nat.le_div_iff_mul_le (show 0<2^(p-7) by positivity)).mpr
      (by omega : 120*2^(p-7)≤A-1)
    have upper := (Nat.div_lt_iff_lt_mul (show 0<2^(p-7) by positivity)).mpr
      (by omega : A-1<121*2^(p-7))
    omega
  have kill := saffron_avoid bad (by decide : Nat.Prime 11) (by decide)
    (ulmus_small bad (by have := (quill_facts bad).2.2.1;omega)) (p-7)
  rw [bits,factor,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),top] at kill
  omega

#print axioms ursinia_seven

end FiveSeedForest
