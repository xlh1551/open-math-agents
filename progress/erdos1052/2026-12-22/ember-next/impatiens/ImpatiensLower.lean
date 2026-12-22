import HawthornPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem imp_lower_residue {r : ℤ} (H : PeonyLower e d j h u q)
    (hu : u=2*v+1) (odd : Odd e) (dm : d ≡ 1 [MOD p])
    (res : (2:ℤ)^(e/2) ≡ r [ZMOD p]) :
    (q:ℤ) ≡ 1+2*(2^v-r)^2 [ZMOD p] := by
  have side : KalmiaSide e d j h u q 1 := Or.inl ⟨rfl,H⟩
  have link := Int.natCast_modEq_iff.mpr (kalmia_partner side odd dm)
  push_cast at link
  have oe := Nat.odd_iff.mp odd
  have pw : (2:ℤ)^e=2*((2:ℤ)^(e/2))^2 := by
    rw [←pow_mul,←pow_succ',show e/2*2+1=e by omega]
  have pow2 : (2:ℤ)^u=2*(2^v)^2 := by rw [hu,pow_succ',mul_comm 2 v,pow_mul]
  have lt := (res.mul_right (2^((u+3)/2))).add_right (q:ℤ)
  have rt := ((res.pow 2).mul_left 2).add_left (1+2^u)
  rw [pw,mul_one] at link
  have id := lt.symm.trans (link.trans rt)
  rw [show (u+3)/2=v+2 by omega,pow_add,pow2] at id
  apply Int.ModEq.add_left_cancel' (r*(2^v*2^2))
  convert id using 1
  ring

#print axioms imp_lower_residue

end FiveSeedForest
