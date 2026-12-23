import QuisqualisEndpoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qis_mod (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0)
    (wide : t+11≤2*a+2) :
    f ≡ 3*2^(t-1) [MOD 143] := by
  have deep := wide.trans (qis_room bad H tp floor cap zero).le
  obtain ⟨dc,dy⟩ := qis_div bad H tp floor cap zero wide deep
  have ph := pav_phase bad H zero (by omega) (by omega)
  have line := pav_line bad H tp floor cap zero
  have ux := H.ux
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have ex : x+1=2*(bayHeight d-1)+t := by omega
  have phase := wei_reduce (by decide +kernel : 2^60 ≡ 1 [MOD 143])
    (by omega : 0=2*(bayHeight d-1)%60)
  rw [pow_zero] at phase
  have shift := nerine_shift H.main (show bayWidth d-x=m-t+1 by omega)
  rw [pow_one] at shift
  have pr := phase.mul_right (2^t)
  rw [←pow_add,←ex,one_mul] at pr
  unfold pavY at dy
  unfold jsnBottom at line
  have pow : (2:ℕ)^t=2*2^(t-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have lc := dc.zero_modEq_nat.add_left (jsnBottom q m t)
  rw [Nat.add_zero] at lc
  unfold jsnBottom at lc
  rw [line] at lc
  have ly := dy.zero_modEq_nat.add_right (2*f)
  rw [zero_add,shift] at ly
  apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 143 2)
  apply ly.trans
  apply ((pr.mul_left 2).add lc).trans
  rw [pow, show 2*(2*2^(t-1))+2*2^(t-1)=2*(3*2^(t-1)) by ring]

theorem qis_multiple (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0)
    (wide : t+11≤2*a+2) :
    0<pavC d t ∧ 2145∣pavC d t := by
  have deep := wide.trans (qis_room bad H tp floor cap zero).le
  have dc := (qis_div bad H tp floor cap zero wide deep).1
  have line := pav_line bad H tp floor cap zero
  have lt := pav_bound H (by omega : t≤m)
  have next := (qis_double (r:=1) bad H tp floor cap zero (by omega) (by omega)).2.1
  rw [pow_one] at next
  have res := (pav_double (pav_digit bad H (by omega) (by omega))
    (pav_digit bad H (by omega) (by omega)) next).1
  exact ⟨by omega,(show Nat.Coprime 15 143 by decide).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero res) dc⟩

theorem qis_product (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0)
    (wide : t+11≤2*a+2) :
    d*(3*2^(t-1)) ≡ 2^e+1 [MOD 143] := by
  have eq := (qis_mod bad H tp floor cap zero wide).symm.mul_left d
  rwa [H.main.df] at eq

#print axioms qis_mod
#print axioms qis_multiple
#print axioms qis_product

end FiveSeedForest
