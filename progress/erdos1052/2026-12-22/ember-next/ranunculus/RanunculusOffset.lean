import RanunculusSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ranunculus_negative (bad : PoppyBad e d) (ep : e.Prime)
    (odd : A%2=1) (ap : A≤2^L) (cp : c≤2^L) (rep : A*e+c=2^a) :
    let s := Nat.log 2 e
    let b := e-2*bayWidth d-s
    4*Nat.log 2 s<63+7*(b+L) ∧ 324*Nat.log 2 s≤17773+295*(b+L) := by
  have e_le := Nat.le_mul_of_pos_left e (show 0<A by omega)
  have le : Nat.log 2 e≤a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_log_le_self 2 ep.ne_zero).trans (by omega))
  apply ranunculus_signed (c:=-(c:ℤ)) bad ep odd ap (by simpa using cp)
  have val : (A:ℤ)*e+c=2^a := by exact_mod_cast rep
  rw [show (A:ℤ)*e=2^a+ -(c:ℤ) by omega]
  exact Int.add_modEq_right_iff.mpr (pow_dvd_pow _ le)

theorem ranunculus_exact (bad : PoppyBad e d) (ep : e.Prime) {c : ℤ}
    (odd : A%2=1) (ap : A≤2^L) (cp : c.natAbs≤2^L)
    (small : c.natAbs+1≤Nat.log 2 e) (rep : (A:ℤ)*e=2^a+c) :
    let s := Nat.log 2 e
    let b := e-2*bayWidth d-s
    4*Nat.log 2 s<63+7*(b+L) ∧ 324*Nat.log 2 s≤17773+295*(b+L) :=
  ranunculus_signed bad ep odd ap cp (marigold_precision ep.pos (by omega) small rep)

#print axioms ranunculus_negative
#print axioms ranunculus_exact

end FiveSeedForest
