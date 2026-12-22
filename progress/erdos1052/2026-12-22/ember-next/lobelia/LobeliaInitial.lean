import KalanchoeTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lb_initial (P : Sweetpea e d j h u g k q) :
    (2^j-d) ≡ kaX (j%4) (u%4) 0 [MOD 15] ∧
    (-1:ℤ) ≡ kaY (j%4) (u%4) 0 [ZMOD 15] ∧ q ≡ kaQ (j%4) (u%4) [MOD 15] := by
  have dp := P.lower.big
  have lt := P.lower.below
  have low := nerine_fifteen P.legal
  have oz := Nat.odd_iff.mp P.odd
  obtain ⟨xx,yy⟩ := ka_first _ (Nat.mod_lt j (by decide)) _ (Nat.mod_lt u (by decide)) (by omega)
  have dm : d ≡ 1 [MOD 15] := by unfold Nat.ModEq;omega
  have sub : 2^j-d ≡ 2^(j%4)-1 [MOD 15] := by
    apply Nat.ModEq.add_right_cancel' d
    have pos := Nat.one_le_pow (j%4) 2 (by decide)
    rw [Nat.sub_add_cancel lt.le]
    apply Nat.ModEq.trans (ka_cycle j)
    apply Nat.ModEq.symm
    exact (dm.add_left _).trans (by rw [Nat.sub_add_cancel pos])
  refine ⟨xx.symm ▸ sub,?_,?_⟩
  · rw [yy];decide
  apply Nat.ModEq.trans (show q ≡ d*q [MOD 15] by simpa using (dm.mul_right q).symm)
  rw [←P.lower.first,add_comm]
  exact ((((ka_cycle u).mul (sub.pow 2)).add_left 1)).trans (Nat.mod_modEq _ _).symm

theorem lb_abs {x : ℤ} (xp : 0<x) (xx : x ≡ a [ZMOD 15]) : x.natAbs ≡ a [MOD 15] := by
  apply Int.natCast_modEq_iff.mp
  rw [Int.natCast_natAbs,abs_of_pos xp]
  exact xx

#print axioms lb_initial
#print axioms lb_abs

end FiveSeedForest
