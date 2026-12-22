import PansyEstimate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pansy_exit (H : Ostara x z T n k F b r y l a E) : False := by
  have room := ostara_room H
  have ap := H.ap
  have kb := H.kb
  have gap := H.gap
  let i := b-a-2
  let G := 2^(b-a)
  have ge : 2^b=2^a*G := by
    unfold G;rw [←pow_add,Nat.add_sub_of_le (by omega)]
  have gs : G=4*2^i := by
    unfold G i
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le (by omega)]
  have scale : 2^b*2^l=G*2^k := by rw [ge,H.kl,pow_add];ring
  obtain ⟨left,right⟩ := ostara_scaled H
  obtain ⟨lo,hi⟩ := pansy_estimate (ostara_head H) H.lead H.yh H.top scale left right
  have ne := pansy_last H G ge
  exact lilac_exit H.hx H.ht H.sumE H.rr H.ar ap
    (by unfold i;omega : b=a+i+2) (by unfold i;omega) (by omega) (by omega)

theorem pansy_impossible (H : Mallow x z T n) : False := by
  obtain ⟨k,F,b,r,h⟩ := nicotiana_scale H
  obtain ⟨y,l,a,E,o⟩ := ostara_data h
  exact pansy_exit o

theorem pansy_upper (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u t m q) :
    2^(m-2)<(q-2^(m-2))^2 := by
  by_contra! sm
  obtain ⟨y,T,n,h⟩ := mallow_data bad H sm
  exact pansy_impossible h

#print axioms pansy_exit
#print axioms pansy_impossible
#print axioms pansy_upper

end FiveSeedForest
