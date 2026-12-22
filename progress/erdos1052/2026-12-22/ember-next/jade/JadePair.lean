import JadeSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jade_pos (H : PeonyLower e d a h u q) (odd : Odd e)
    (dm : d ≡ 1 [MOD L]) (sign : 2^(e/2) ≡ 1 [MOD L]) :
    2^((u+3)/2)+q ≡ 3+2^u [MOD L] := by
  have pow : 2^e ≡ 2 [MOD L] := by
    have := Nat.odd_iff.mp odd
    conv_lhs => rw [show e=e/2*2+1 by omega,pow_succ,pow_mul]
    simpa using (sign.pow 2).mul_right 2
  have link := ((sign.symm.mul_right (2^((u+3)/2))).add_right q).trans (jade_partner H odd dm pow)
  rwa [one_mul] at link

theorem jade_neg (H : PeonyLower e d a h u q) (odd : Odd e)
    (dm : d ≡ 1 [MOD L]) (sign : 2^(e/2)+1 ≡ 0 [MOD L]) :
    q ≡ 3+2^u+2^((u+3)/2) [MOD L] := by
  have pow : 2^e ≡ 2 [MOD L] := by
    have := Nat.odd_iff.mp odd
    conv_lhs => rw [show e=e/2*2+1 by omega,pow_succ,pow_mul]
    have sq : (2^(e/2))^2 ≡ 1 [MOD L] := by
      apply Nat.ModEq.add_right_cancel' (2^(e/2))
      have prod := sign.mul_right (2^(e/2))
      rw [zero_mul] at prod
      have aux := prod.trans sign.symm
      rwa [add_mul,one_mul,←sq,add_comm (2^(e/2)) 1] at aux
    simpa using sq.mul_right 2
  have rel := (jade_partner H odd dm pow).add_right (2^((u+3)/2))
  have aux := (sign.mul_right (2^((u+3)/2))).add_right q
  rw [add_mul,one_mul,zero_mul,zero_add,add_right_comm] at aux
  exact aux.symm.trans rel

#print axioms jade_pos
#print axioms jade_neg

end FiveSeedForest
