import UrsiniaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_nibble (legal : Ivy (d-1)) (bits : d-1=A-1+2^p*B)
    (lead : 2^p<2*A) (size : A≤2^p) (ap : 0<A) (high : 4≤p) (even : 2∣B) :
    15*2^p≤16*(A-1) := by
  have factor : 2^p=2^(p-4)*16 := by
    rw [show (16:ℕ)=2^4 by decide,←pow_add,Nat.sub_add_cancel high]
  have div : (d-1)/2^(p-4)=(A-1)/2^(p-4)+16*B := by
    rw [bits,factor,mul_assoc,Nat.add_mul_div_left _ _ (by positivity)]
  have dv : 15∣B := by
    have low : (d-1)/2^p=B := by
      rw [bits,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
    apply Nat.dvd_of_mod_eq_zero
    apply nerine_fifteen
    rw [←low]
    exact ixora_zero legal (by rw [low];omega)
  have upper := (Nat.div_lt_iff_lt_mul (show 0<2^(p-4) by positivity)).mpr
    (by omega : A-1<16*2^(p-4))
  have lower := (Nat.le_div_iff_mul_le (show 0<2^(p-4) by positivity)).mpr
    (by omega : 8*2^(p-4)≤A-1)
  have pre := nerine_prefix legal (p-4)
  rw [div] at pre
  have target : 15≤(A-1)/2^(p-4) := by omega
  have val := (Nat.le_div_iff_mul_le (show 0<2^(p-4) by positivity)).mp target
  omega

#print axioms ursinia_nibble

end FiveSeedForest
