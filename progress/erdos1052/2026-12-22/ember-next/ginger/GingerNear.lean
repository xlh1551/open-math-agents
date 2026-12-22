import GingerLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ginger_miss (H : GingerRecord e d j h u g m q k) (pos : 0<e)
    (odd : e%2=1) (short : u≤Nat.log 2 e+13)
    (step : 4∣b) (left : 2*2^u≤2*(e*b)+e) (right : 2*(e*b)≤2*2^u+e) :
    False := by
  have far := H.far
  have gr := H.cap
  have sc := H.scale
  have qp := H.upper
  have base := Nat.pow_log_le_self 2 pos.ne'
  have qlt := qp.trans_le ((Nat.pow_le_pow_right (by decide : 0<2)
    (show m≤Nat.log 2 e by omega)).trans base)
  have small := (Nat.pow_le_pow_right (by decide : 0<2)
    (show (u+3)/2+2≤Nat.log 2 e by omega)).trans base
  rw [pow_add] at small
  have sp := H.witness.lower.split
  have eq := H.witness.eq
  have close : e*k<e*b+2*e ∧ e*b<e*k+2*e := by
    rcases eq with ⟨_,a⟩|⟨_,a⟩ <;> omega
  have hi : k<b+2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le e)
    rw [mul_add,mul_comm e 2];exact close.1
  have lo : b<k+2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le e)
    rw [mul_add,mul_comm e 2];exact close.2
  have dv : 4∣e*b := dvd_mul_of_dvd_right step _
  have ek := H.ek
  rcases (show k=b ∨ k=b+1 ∨ b=k+1 by omega) with z|z|z
  · rw [z] at ek;omega
  · rw [z,mul_add,mul_one] at ek;omega
  rw [z,mul_add,mul_one] at dv;omega

theorem ginger_dyadic (H : GingerRecord e d j h u g m q k) (pos : 0<e)
    (odd : e%2=1) (left : 16384*e≤16384*2^a+e)
    (right : 16384*2^a≤16384*e+e) : Nat.log 2 e+14≤u := by
  by_contra! fail
  have near := H.dist
  have al : Nat.log 2 e≤a := by
    by_contra! low
    have b := (Nat.pow_le_pow_right (by decide : 0<2)
      (show a+1≤Nat.log 2 e by omega)).trans (Nat.pow_log_le_self 2 pos.ne')
    rw [pow_succ] at b;omega
  have ah : a≤Nat.log 2 e+1 := by
    by_contra! high
    have b := Nat.pow_le_pow_right (by decide : 0<2)
      (show Nat.log 2 e+1+1≤a by omega)
    rw [pow_succ] at b
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) e
    omega
  let b := 2^(u-a)
  have dv : 4∣b := pow_dvd_pow 2 (by omega : 2≤u-a)
  have small : b≤8192 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : u-a≤13)
  have bound := Nat.mul_le_mul_left e small
  have eq : 2^a*b=2^u := by unfold b;rw [←pow_add,show a+(u-a)=u by omega]
  have l := Nat.mul_le_mul_right b left
  have r := Nat.mul_le_mul_right b right
  rw [mul_assoc,add_mul,mul_assoc 16384 (2^a),eq] at l
  rw [mul_assoc,eq,add_mul,mul_assoc 16384 e] at r
  exact ginger_miss H pos odd (by omega) dv (by omega) (by omega)

#print axioms ginger_miss
#print axioms ginger_dyadic

end FiveSeedForest
