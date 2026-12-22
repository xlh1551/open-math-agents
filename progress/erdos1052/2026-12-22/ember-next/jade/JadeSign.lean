import IrisCandidate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jade_sign (ep : e.Prime) (odd : Odd e) :
    ((e%8=1 ∨ e%8=7) ∧ 2^(e/2) ≡ 1 [MOD e]) ∨
    ((e%8=3 ∨ e%8=5) ∧ 2^(e/2)+1 ≡ 0 [MOD e]) := by
  let : Fact e.Prime := ⟨ep⟩
  have parity := Nat.odd_iff.mp odd
  have ne : e≠2 := by omega
  have two : (2:ZMod e)≠0 := by
    have h := ep.two_le
    have lo : ¬e∣2 := fun dv => by have := Nat.le_of_dvd (by decide : 0<2) dv;omega
    have : ((2:ℕ):ZMod e)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp lo
    simpa using this
  have iff := (ZMod.euler_criterion e two).symm.trans (ZMod.exists_sq_eq_two_iff ne)
  by_cases yes : e%8=1 ∨ e%8=7
  · refine Or.inl ⟨yes,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    push_cast
    exact iff.mpr yes
  have neg := (ZMod.pow_div_two_eq_neg_one_or_one e two).resolve_left (mt iff.mp yes)
  refine Or.inr ⟨by omega,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [neg,neg_add_cancel]

theorem jade_identity (H : PeonyLower e d a h u q) (odd : Odd e) :
    d*(2^(e/2)*2^((u+3)/2)+q) = 1+2^e+2^u*d^2 := by
  have split := H.split
  have parity := Nat.odd_iff.mp odd
  have eq := H.first
  rw [←pow_add,show e/2+(u+3)/2=a+u+1 by omega,pow_succ',pow_add,split,pow_add,
    mul_comm 2 a,pow_mul]
  have sub := Nat.sub_add_cancel H.below.le
  generalize 2^a-d=D at eq sub
  rw [←sub]
  nlinarith only [eq]

theorem jade_partner (H : PeonyLower e d a h u q) (odd : Odd e)
    (dm : d ≡ 1 [MOD L]) (pow : 2^e ≡ 2 [MOD L]) :
    2^(e/2)*2^((u+3)/2)+q ≡ 3+2^u [MOD L] := by
  have id := (dm.symm.mul_left (2^(e/2)*2^((u+3)/2)+q))
  rw [mul_one,mul_comm _ d,jade_identity H odd] at id
  have right := (pow.add_left 1).add ((dm.pow 2).mul_left (2^u))
  rw [one_pow,mul_one] at right
  exact id.trans right

#print axioms jade_sign
#print axioms jade_identity
#print axioms jade_partner

end FiveSeedForest
