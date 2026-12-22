import ImpatiensCandidates

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem imp_shift (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (shift : r=A*(p-1)+2*k+1) :
    e/2=(p/2)*(r+A)+k := by
  have hp := Nat.odd_iff.mp op
  have pr : p-1=p/2*2 := by omega
  have eq : r=2*(p/2*A+k)+1 := by rw [shift,pr];ring
  rw [kalmia_half op orr fac,mul_add]
  omega

theorem imp_positive (pp : p.Prime) (op : Odd p)
    (plus : Even b ∨ p%8=1 ∨ p%8=7) :
    2^(p/2*b) ≡ 1 [MOD p] := by
  rw [pow_mul]
  rcases jade_sign pp op with ⟨_,sig⟩|⟨cl,sig⟩
  · simpa only [one_pow] using sig.pow b
  have ev : Even b := plus.resolve_right (by omega)
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sig
  push_cast at eq
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [eq_neg_of_add_eq_zero_left eq,ev.neg_pow,one_pow]

theorem imp_negative (pp : p.Prime) (op : Odd p) (ob : Odd b)
    (minus : p%8=3 ∨ p%8=5) :
    2^(p/2*b)+1 ≡ 0 [MOD p] := by
  rw [pow_mul]
  obtain ⟨_,sig⟩ := (jade_sign pp op).resolve_left (by omega)
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sig
  push_cast at eq
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [eq_neg_of_add_eq_zero_left eq,ob.neg_pow,one_pow,neg_add_cancel]

#print axioms imp_shift
#print axioms imp_positive
#print axioms imp_negative

end FiveSeedForest
