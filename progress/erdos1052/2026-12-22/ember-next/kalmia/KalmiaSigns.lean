import KalmiaLimit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kalmia_half (op : Odd p) (orr : Odd r) (fac : e=p*r) :
    e/2=p/2*r+r/2 := by
  have hp : p=p/2*2+1 := by have := Nat.odd_iff.mp op;omega
  have hr : r=r/2*2+1 := by have := Nat.odd_iff.mp orr;omega
  have eq : e=(p/2*r+r/2)*2+1 := by
    rw [fac]
    nlinarith only [congrArg (· * r) hp,hr]
  omega

theorem kalmia_plus (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (sign : 2^(p/2) ≡ 1 [MOD L]) :
    2^(e/2) ≡ 2^(r/2) [MOD L] ∧ 2^e ≡ 2^r [MOD L] := by
  have hm : 2^(e/2) ≡ 2^(r/2) [MOD L] := by
    rw [kalmia_half op orr fac,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (sign.pow r).mul_right (2^(r/2))
  have odd := Nat.odd_iff.mp (show Odd e by rw [fac];exact op.mul orr)
  have rr := Nat.odd_iff.mp orr
  refine ⟨hm,?_⟩
  have l := (hm.pow 2).mul_right 2
  rwa [←pow_mul,←pow_mul,←pow_succ,←pow_succ,show e/2*2+1=e by omega,
    show r/2*2+1=r by omega] at l

theorem kalmia_minus (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (sign : 2^(p/2)+1 ≡ 0 [MOD L]) :
    2^(e/2)+2^(r/2) ≡ 0 [MOD L] ∧ 2^e ≡ 2^r [MOD L] := by
  have odd := Nat.odd_iff.mp (show Odd e by rw [fac];exact op.mul orr)
  have rr := Nat.odd_iff.mp orr
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sign
  push_cast at eq
  have hm : (2:ZMod L)^(e/2) = -2^(r/2) := by
    rw [kalmia_half op orr fac,pow_add,pow_mul,eq_neg_of_add_eq_zero_left eq,
      orr.neg_pow,one_pow,neg_one_mul]
  constructor
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [hm,neg_add_cancel]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  conv_lhs => rw [show e=e/2*2+1 by omega,pow_succ,pow_mul,hm,neg_sq]
  rw [←pow_mul,←pow_succ,show r/2*2+1=r by omega]

#print axioms kalmia_half
#print axioms kalmia_plus
#print axioms kalmia_minus

end FiveSeedForest
