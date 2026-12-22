import OstaraStrip

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ostara_leading (ht : Lilac T n) (le : l<n) (lp : 4≤l)
    (lk : l<k) (eq : T=2^k*C+B) (lo : 2^(l-1)<B) (hi : B<2^l) :
    15*2^l≤16*B := by
  obtain ⟨D,id⟩ := pow_dvd_pow 2 (show l+1≤k by omega)
  rw [pow_succ] at id
  have cut : T=B+2^l*(2*D*C) := by rw [eq,id];ring
  have top : T/2^l=2*D*C := by
    rw [cut,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hi,zero_add]
  have ev := ht.even l (by omega) (by rw [top,mul_assoc];omega)
  rw [top] at ev
  have hp : 2^l=16*2^(l-4) := by
    rw [show (16:ℕ)=2^4 by decide,←pow_add,Nat.add_sub_of_le lp]
  have hp' : 2^(l-1)=8*2^(l-4) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(l-4)=l-1 by omega]
  have place : T/2^(l-4)=B/2^(l-4)+16*(2*D*C) := by
    rw [cut,hp,mul_comm 16 (2^(l-4)),mul_assoc (2^(l-4)) 16,Nat.add_mul_div_left _ _ (by positivity)]
  have mem := ht.crop (l-4) (by omega)
  rw [show T/2^(l-4)%240=B/2^(l-4)%240 by omega] at mem
  have := nicotiana_leading (by omega : 8*2^(l-4)≤B) (by omega) mem
  omega

theorem ostara_head (H : Ostara x z T n k F b r y l a E) : 11*2^l<16*y := by
  have wide := ostara_wide H
  have pp := ostara_room H
  have ap := H.ap
  have gap := H.gap
  have kl := H.kl
  have fq := H.fq
  have qj := Nat.pow_le_pow_right (by decide : 0<2) wide
  rw [pow_add] at qj
  obtain ⟨C,eq⟩ := ostara_strip H
  have lead : 15*2^l≤16*(y+F) := by
    by_cases low : y+F<2^l
    · exact ostara_leading H.ht (by omega) (by omega) (by omega) eq
        (by have := H.yl;omega) low
    omega
  omega

#print axioms ostara_leading
#print axioms ostara_head

end FiveSeedForest
