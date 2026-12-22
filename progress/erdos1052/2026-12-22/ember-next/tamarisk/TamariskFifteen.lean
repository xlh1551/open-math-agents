import TamariskLabel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tamarisk_fifteen (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) : (2^j-d)^2 ≡ 1 [MOD 15] := by
  have dm : d ≡ 1 [MOD 15] := by unfold Nat.ModEq;have := nerine_fifteen H.legal;have := H.lower.big;omega
  have ym : Y ≡ 1 [MOD 15] := by unfold Nat.ModEq;have := nerine_fifteen T.legal;have := T.oy.pos;omega
  have am : A ≡ 1 [MOD 15] := T.phase
  have sum := T.sum
  have link : 1+L ≡ 2^u [MOD 15] := by
    apply (dm.symm.add_right L).trans
    rw [sum]
    simpa only [mul_one] using ym.mul_left (2^u)
  have pay := T.pay
  have qv : q ≡ 2^u+1 [MOD 15] := by
    have aux := (am.pow 2).mul_right q
    rw [one_pow,one_mul,←pay] at aux
    apply aux.symm.trans
    apply (am.mul_left 2 |>.add_left L).trans
    rw [mul_one,show L+2=1+L+1 by omega]
    exact link.add_right 1
  have both := (dm.mul qv)
  rw [one_mul,←H.lower.first] at both
  have rem := Nat.ModEq.add_right_cancel' 1 both
  apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 15 2).pow_right u)
  rwa [mul_one]

#print axioms tamarisk_fifteen

end FiveSeedForest
