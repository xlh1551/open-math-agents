import LantanaRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_period (op : Odd p) (oq : Odd r)
    (fac : e=p*r) (gap : r=p+g) :
    2^(e/2) ≡ 2^(g/2) [MOD p] ∧ 2^(e/2+g/2) ≡ 1 [MOD r] →
    2^e ≡ 2*2^g [MOD p] ∧ 2^(e+g) ≡ 2 [MOD r] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp oq
  have eo := Nat.odd_iff.mp (show Odd e by rw [fac];exact op.mul oq)
  intro h
  have a := (h.1.pow 2).mul_left 2
  have b := (h.2.pow 2).mul_left 2
  rw [←pow_mul,←pow_mul,←pow_succ',show e/2*2+1=e by omega,show g/2*2=g by omega] at a
  rw [←pow_mul,one_pow,mul_one,←pow_succ',show (e/2+g/2)*2+1=e+g by omega] at b
  exact ⟨a,b⟩

theorem myrtle_half (pp : p.Prime) (rp : r.Prime) (op : Odd p) (oq : Odd r)
    (fac : e=p*r) (gap : r=p+g) :
    2^(e/2) ≡ 2^(g/2) [MOD p] ∧ 2^(e/2+g/2) ≡ 1 [MOD r] := by
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp oq
  have eo := Nat.odd_iff.mp (show Odd e by rw [fac];exact op.mul oq)
  have left : e/2=(p-1)*((r+1)/2)+g/2 := by
    have hp : p-1+1=p := Nat.sub_add_cancel pp.pos
    have hr : (r+1)/2*2=r+1 := by omega
    nlinarith only [congrArg (· * (r+1)) hp,congrArg ((p-1)*·) hr,fac,gap,
      show e/2*2+1=e by omega,show g/2*2=g by omega]
  have right : e/2+g/2=(r-1)*((p+1)/2) := by
    have hr : r-1+1=r := Nat.sub_add_cancel rp.pos
    have hp : (p+1)/2*2=p+1 := by omega
    nlinarith only [congrArg (· * (p+1)) hr,congrArg ((r-1)*·) hp,fac,gap,
      show e/2*2+1=e by omega,show g/2*2=g by omega]
  constructor
  · have fer := Nat.ModEq.pow_card_sub_one_eq_one pp (Nat.coprime_two_left.mpr op)
    rw [left,pow_add,pow_mul]
    simpa using (fer.pow ((r+1)/2)).mul_right (2^(g/2))
  have fer := Nat.ModEq.pow_card_sub_one_eq_one rp (Nat.coprime_two_left.mpr oq)
  rw [right,pow_mul]
  simpa using fer.pow ((p+1)/2)

#print axioms myrtle_period
#print axioms myrtle_half

end FiveSeedForest
