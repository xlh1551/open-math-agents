import TulipShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_fifteen (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (large : 1<A)
    (ar : A*R=(A-1)^3+1) (rq : q=R+(2^l)^3*t) :
    2^(3*l)*t ≡ 2^u [MOD 15] := by
  have am : A ≡ 1 [MOD 15] := T.phase
  have pm : A-1 ≡ 0 [MOD 15] := by unfold Nat.ModEq;have := T.phase;omega
  have rm : R ≡ 1 [MOD 15] := by
    have eq := am.symm.mul_right R
    rw [one_mul,ar] at eq
    have hit := (pm.pow 3).add_right 1
    rw [zero_pow (by decide : 3≠0),zero_add] at hit
    exact eq.trans hit
  have dm : d ≡ 1 [MOD 15] := by
    unfold Nat.ModEq
    have := nerine_fifteen H.legal
    have := H.lower.big
    omega
  have eq := dm.symm.mul_right q
  rw [one_mul,←H.lower.first,rq] at eq
  have f := ((tamarisk_fifteen H T).mul_left (2^u)).add_right 1
  rw [mul_one,add_comm (2^u) 1] at f
  have step := Nat.ModEq.add_left_cancel rm (eq.trans f)
  rwa [←pow_mul,mul_comm l 3] at step

#print axioms tulip_fifteen

end FiveSeedForest
