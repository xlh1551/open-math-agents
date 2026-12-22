import EuphorbiaOdd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem euphorbia_even (data : Delphinium D Y w u z) (val : z=1+2^v+2^L*s)
    (vp : 4≤v) (vl : v<L) (lw : 2*L<w)
    (va : 2*v≤a) (al : a<L) (_lb : L<a+v)
    (sum : 2^a=1+(1+2^v)*H) :
    ∃ A, 1≤A ∧ A≤2^(L-1) ∧ D+1+2^L*s ≡ A+2^(a+v) [MOD 2^(a+v+1)] := by
  let A := 2^a-H
  let b := a+v
  have lm : H<2^a := by rw [sum];nlinarith only [Nat.zero_le (2^v*H)]
  have room := data.room
  have root := delphinium_root data val vl lw (r:=b+1) (by unfold b;omega) (by unfold b;omega)
  have ae : A+H=2^a := Nat.sub_add_cancel lm.le
  have id : (1+2^v)*A=1+2^b := by
    unfold b
    rw [pow_add]
    nlinarith only [sum,congrArg ((1+2^v)*·) ae]
  have top : 2^a≤2^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨A,by omega,by omega,?_⟩
  have odd : Odd (1+2^v) := Nat.odd_iff.mpr (by
    have := dvd_pow_self 2 (by omega : v≠0);omega)
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right _).symm
  have tail : (1+2^v)*2^b ≡ 2^b [MOD 2^(b+1)] := by
    rw [mul_comm];exact borage_low (Nat.odd_iff.mp odd)
  refine root.trans (Nat.ModEq.symm ?_)
  change (1+2^v)*(A+2^b) ≡ 1 [MOD 2^(b+1)]
  rw [mul_add,id]
  have dv := (dvd_refl (2^(b+1))).modEq_zero_nat.add_left 1
  rw [add_zero,pow_succ, mul_two,←add_assoc] at dv
  rw [←mul_two (2^b),←pow_succ] at dv
  exact (tail.add_left _).trans dv

#print axioms euphorbia_even

end FiveSeedForest
