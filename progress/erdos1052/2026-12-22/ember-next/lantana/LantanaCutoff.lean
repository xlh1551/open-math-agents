import LantanaPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_cutoff (P : LantanaPower t m v b C) (shape : q=C+2^m*(2^v-1)^2)
    (vp : 1≤v) :
    (2^t<q → b<v ∧ m=0) ∧ (q≤2^t → v≤b) := by
  obtain ⟨_,_,pw⟩ := lantana_pow P
  have add : 2^v-1+1=2^v := Nat.sub_add_cancel (show 1≤2^v from (show 0<2^v by positivity))
  have eq : q+2*2^(m+v)=C+2^t+2^m := by
    have sq : (2^v-1)^2+2*2^v=(2^v)^2+1 := by
      nlinarith only [congrArg (· ^ 2) add,add]
    rw [pow_add]
    nlinarith only [shape,pw,congrArg (2^m*·) sq]
  have total := P.total
  have bt := P.bt
  have lt : 2^m≤2^(m+v) := Nat.pow_le_pow_right (by decide) (by omega)
  have mp : 0<2^m := by positivity
  rw [P.cc] at eq
  constructor
  · intro gt
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (show 2^(m+v)<2^(t-b) by omega)
    have := P.side
    omega
  intro le
  have cmp : 2^(t-b)<2^(m+v+1) := by rw [pow_succ'];omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cmp
  omega

#print axioms lantana_cutoff

end FiveSeedForest
