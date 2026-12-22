import PeonyThird

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_eliminate {X U V : ZMod e}
    (eq : 3*X^3+6*X=6*X^2+2*U) (v : V+3=2*U) :
    81*(X^4)^3+144*V^2*X^4=216*V*(X^4)^2+16*U^4 := by
  have cube : 9*X^6-12*V*X^2=4*U^2 := by
    linear_combination (3*X^3+6*X+6*X^2+2*U)*eq - 12*X^2*v
  linear_combination (9*X^6-12*V*X^2+4*U^2)*cube

theorem peony_reduce (H : PeonyLower e d a h u q) (ep : e.Prime) (odd : Odd e)
    (ne : ¬3∣d) (le : e≤3*a) (rp : 0<R)
    (eq : (2^a-d)^3+2^(3*a-e)=d*R) :
    let Z := (2:ZMod e)^(4*a)
    let U := ((R+1:ℕ):ZMod e)
    let V := ((2*R-1:ℕ):ZMod e)
    81*Z^3+144*V^2*Z=216*V*Z^2+16*U^4 := by
  intro Z U V
  have dm := sorrel_mod ep odd H.dvd ne
  have ed : (d:ZMod e)=1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr dm
  have fer := Nat.ModEq.pow_card_sub_one_eq_one ep (Nat.coprime_two_left.mpr odd)
  have two := fer.mul_right 2
  rw [←pow_succ,Nat.sub_add_cancel ep.one_lt.le,one_mul] at two
  have t := (ZMod.natCast_eq_natCast_iff _ _ _).mpr two
  push_cast at t
  let X := (2:ZMod e)^a
  have link : 2*(2:ZMod e)^(3*a-e)=X^3 := by
    unfold X
    calc
      2*(2:ZMod e)^(3*a-e) = 2^e*2^(3*a-e) := by rw [t]
      _ = (2^a)^3 := by rw [←pow_add,Nat.add_sub_of_le le,←pow_mul,mul_comm a 3]
  have cast := congrArg (Nat.cast : ℕ → ZMod e) eq
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_sub H.below.le,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_mul,ed,Nat.cast_ofNat,one_mul] at cast
  change (X-1)^3+2^(3*a-e)=(R:ZMod e) at cast
  have v : V+3=2*U := by
    have id : 2*R-1+3=2*(R+1) := by omega
    unfold V U
    have res := congrArg (Nat.cast : ℕ → ZMod e) id
    push_cast at res ⊢
    exact res
  have eqZ : Z=X^4 := by unfold Z X;rw [mul_comm 4 a,pow_mul]
  rw [eqZ]
  apply peony_eliminate _ v
  unfold U
  push_cast
  linear_combination 2*cast - link

#print axioms peony_eliminate
#print axioms peony_reduce

end FiveSeedForest
