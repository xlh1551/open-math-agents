import ParsleyAbsorb

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem parsley_forest (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) (big : 225≤a) (le : p≤a) :
    e<9*a^4*(e+4-4*F.cost m) := by
  let G := e+4-4*F.cost m
  let u := elmDistance e (2*F.width)
  let w := max (8*Nat.log 2 p+16) (120*G)
  have gp : 3≤G := by have := fern_forest F mm least odd dvd;unfold G;omega
  have kp : 0<parsleyK a := by have := (parsley_slope big le).2;omega
  have main : 2*e<18*a^4*G := by
    by_cases sm : p<23
    · exact (tansy_bound F mm least prime odd dvd low dv).trans_le
        (Nat.mul_le_mul_right _ (parsley_small sm big))
    have tr : e≤max (8*Nat.log 2 p+16) (u+G+15)*tansyLift p :=
      oregano_forest F mm least prime odd dvd (by omega) dv
    obtain ⟨far,upper,init⟩ := parsley_gap big le gp
    change 20*(G+15)≤w at far
    change w≤parsleyK a*G at upper
    change 100*(G+8)≤parsleyK a*w at init
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right G (parsley_coeff big))
    by_cases near : e≤parsleyK a*w
    · exact tansy_small kp (by omega) near upper
    have lg : 8*Nat.log 2 p+16≤w := le_max_left _ _
    have gt : w<u := by
      by_contra! bad
      exact near (parsley_absorb big le far (tr.trans (Nat.mul_le_mul_right _ (by omega))))
    have lo : 2*F.width≤e := by
      by_contra! high
      have single := tansy_single F mm least odd dvd (init.trans_lt (by omega))
      have short : u≤G+2 := (gardenia_wide F mm least odd dvd single high).1
      omega
    have cap : e≤parsleyK a*u :=
      parsley_absorb big le (far.trans gt.le) (tr.trans (Nat.mul_le_mul_right _ (by omega)))
    exact tansy_square kp cap (iris_narrow F mm least prime odd dvd lo)
  rw [show 18*a^4*G=2*(9*a^4*G) by ring] at main
  exact Nat.lt_of_mul_lt_mul_left main

#print axioms parsley_forest

end FiveSeedForest
