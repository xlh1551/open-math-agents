import SweetpeaThree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sweetpea_negative (legal : Ivy (d-1)) (dp : 0<d) (od : Odd d)
    (odd : Odd u) (first : 2^u*D^2+1=d*q)
    (main : 2^u*d^2+1 ≡ d*q [MOD 2^j]) (room : u<j)
    (lo : u<2*w) (hi : w≤u) (dv : 2^w∣d+A) :
    2^u≤A*(2+A*q) := by
  by_contra! small
  have qp : 0<q := by by_contra! no;rw [show q=0 by omega,mul_zero] at first;omega
  have ap : A<2^w := by
    have sq : A^2≤A*(2+A*q) := by
      rw [pow_two];apply Nat.mul_le_mul_left;have := Nat.le_mul_of_pos_right A qp;omega
    have bound := (sq.trans_lt small).trans_le (Nat.pow_le_pow_right (by decide) lo.le)
    rw [mul_comm 2 w,pow_mul] at bound
    exact lt_of_not_ge (fun le => bound.not_ge (Nat.pow_le_pow_left le _))
  have ao : Odd A := by
    have hit := (dvd_pow_self 2 (by omega : w≠0)).trans dv
    have := Nat.odd_iff.mp od
    exact Nat.odd_iff.mpr (by omega)
  have md := main.of_dvd (pow_dvd_pow 2 (show u+1≤j by omega))
  have sq := pow_dvd_pow 2 (show u+1≤w*2 by omega)
  rw [pow_succ] at md
  rw [pow_succ,pow_mul] at sq
  have up := sweetpea_inverse md (pow_dvd_pow 2 hi) sq dv (ao.mul od.pow)
  rw [←pow_succ] at up
  have div := sweetpea_separator legal dp small up
  have := sweetpea_two odd
  exact sweetpea_miss (sweetpea_low legal dp ap dv) (sweetpea_three legal dp odd first) (by omega)

#print axioms sweetpea_negative

end FiveSeedForest
