import FernCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_window :
    ∀w∈ivyWords 8,(200≤w → 207≤w) ∧ (216≤w → 222≤w) := by decide +kernel

theorem fern_digits (legal : Ivy (d-1)) (big : 1<d) (high : 3≤h)
    (base : d+D=2^h*X) (low : X≤D) (exp : X=2^k) :
    (4*D<7*X → 32*D<49*X) ∧ (4*D<5*X → 32*D<34*X) := by
  have pad : Ivy (256*d-1) := by
    rw [show 256*d-1=16*(16*(d-1)+15)+15 by omega]
    exact legal.ones.ones
  have hit := ivy_words pad 8 (k+3)
  rw [pow_add,←exp] at hit
  let Y := (256*d-1)/(X*8)
  have w := fern_window (Y%256) hit
  have pos : 0<X := by rw [exp];positivity
  have left : Y*(X*8)≤256*d-1 := Nat.div_mul_le_self _ _
  have right : 256*d-1<(Y+1)*(X*8) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0<X*8)).mp (Nat.lt_succ_self Y)
  have dv : 256∣32*2^h := by
    rw [show 32=2^5 by decide,←pow_add]
    exact pow_dvd_pow 2 (by omega : 8≤5+h)
  have top : Y+33≤32*2^h := by
    by_contra! no
    nlinarith only [left,base,low,Nat.mul_le_mul_right X (show 32*2^h≤Y+32 by omega),
      show (256*d-1)+1=256*d by omega]
  have test (b : ℕ) : 32*D<b*X ↔ 32*2^h≤Y+b := by
    constructor
    · intro small
      by_contra! no
      have cmp := Nat.mul_le_mul_right X (show Y+b+1≤32*2^h by omega)
      nlinarith only [right,base,small,cmp,show (256*d-1)+1=256*d by omega]
    intro up
    nlinarith only [left,base,Nat.mul_le_mul_right X up,show (256*d-1)+1=256*d by omega]
  constructor
  · intro s
    have := (test 56).mp (by omega)
    exact (test 49).mpr (by omega)
  intro s
  have := (test 40).mp (by omega)
  exact (test 34).mpr (by omega)

#print axioms fern_window
#print axioms fern_digits

end FiveSeedForest
