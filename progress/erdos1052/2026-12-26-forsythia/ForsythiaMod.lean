import EricaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem frs_dyadic (H : EndiveRecord e d j h u g m t f x q)
    (lx : i≤x+2) (le : i≤e+1) :
    (((d-1)%2^i+1)*(pavY d m t%2^i)+2)%2^i=
      (((d-1)%2^i+1)*(jsnBottom q m t%2^i))%2^i := by
  have ux := H.ux
  have off := H.offset
  have ou := H.ou
  have big := H.main.big
  have shift := nerine_shift H.main (show j-x=m-t+1 by omega)
  rw [pow_one] at shift
  change pavY d m t+2*f=2*2^(x+1)+jsnBottom q m t at shift
  have sh : pavY d m t+2*f ≡ jsnBottom q m t [MOD 2^i] := by
    rw [shift,←pow_succ' 2 (x+1)]
    exact Nat.add_modEq_right_iff.mpr (pow_dvd_pow 2 lx)
  have md := sh.mul_left d
  rw [mul_add,mul_left_comm d 2,H.main.df,mul_add 2 (2^e),mul_one,add_left_comm] at md
  have drop : 2^i∣2*2^e := by
    rw [←pow_succ' 2 e]
    exact pow_dvd_pow 2 le
  have aux := drop.zero_modEq_nat.add_right (d*pavY d m t+2)
  rw [zero_add] at aux
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  exact ((pre.mul (Nat.mod_modEq (pavY d m t) (2^i))).add_right 2).trans
    ((aux.trans md).trans (pre.mul (Nat.mod_modEq (jsnBottom q m t) (2^i))).symm)

theorem frs_mod (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (le : i≤302) :
    (((d-1)%2^i+1)*(pavY d m t%2^i)+2)%2^i=
      (((d-1)%2^i+1)*(jsnBottom q m t%2^i))%2^i := by
  have ux := H.ux
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have ou := H.ou
  have large := H.large
  have eq : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
    unfold elmDistance
    omega
  have height := (waterlily_room bad eq).2.1
  exact frs_dyadic H (by omega) (by omega)

#print axioms frs_dyadic
#print axioms frs_mod

end FiveSeedForest
