import YlangRow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ylang_transfer (one : YlangRow e d s r q k z) (two : YlangRow f x s r p l z)
    (room : t ≤ s+r) : (d-1 ≡ x-1 [MOD 2^t]) ↔ e*k ≡ f*l [MOD 2^t] := by
  have same : q+e*k=p+f*l := Nat.add_right_cancel (one.eq.trans two.eq.symm)
  have mul := (one.inv.of_dvd (pow_dvd_pow 2 room)).trans
    (two.inv.of_dvd (pow_dvd_pow 2 room)).symm
  have add : q+e*k ≡ p+f*l [MOD 2^t] := by rw [same]
  constructor
  · intro low
    have dd := low.add_right 1
    rw [Nat.sub_add_cancel one.pos,Nat.sub_add_cancel two.pos] at dd
    have cop := Nat.coprime_of_mul_modEq_one q (show d*q ≡ 1 [MOD 2^t] by
      rw [mul_comm]; exact one.inv.of_dvd (pow_dvd_pow 2 room))
    have eq := Nat.ModEq.cancel_right_of_coprime cop.symm (mul.trans (dd.symm.mul_left p))
    exact Nat.ModEq.add_left_cancel eq add
  intro low
  have eq := Nat.ModEq.add_right_cancel low add
  have cop := Nat.coprime_of_mul_modEq_one d (one.inv.of_dvd (pow_dvd_pow 2 room))
  have dd := Nat.ModEq.cancel_left_of_coprime cop.symm (mul.trans (eq.symm.mul_right x))
  exact dd.sub_right one.pos two.pos

theorem ylang_even (low : e ≡ f [MOD 2^t]) (l4 : l%4=2) :
    e*l ≡ f*l [MOD 2^(t+1)] := by
  have hit := (low.mul_right' 2).mul_right (l/2)
  rw [mul_assoc,mul_assoc f,show 2*(l/2)=l by omega] at hit
  rw [pow_succ]
  exact hit

theorem ylang_extend (low : d ≡ x [MOD 2^t]) (high : d/2^t%2^j=x/2^t%2^j) :
    d ≡ x [MOD 2^(t+j)] := by
  unfold Nat.ModEq at *
  rw [pow_add,Nat.mod_mul,Nat.mod_mul,low,high]

#print axioms ylang_transfer
#print axioms ylang_even
#print axioms ylang_extend

end FiveSeedForest
