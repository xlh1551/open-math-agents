import LantanaPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_growth (s : ℕ) (le : 16≤s) : 32*(s+3)≤2^s := by
  induction s, le using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ];omega

theorem lantana_room (large : 65536≤e) (pe : p≤e) (window : 2^(u+r)≤7*p)
    (distance : u=elmDistance e (2*j)) (height : 4*h≤e+1)
    (bad : e+15<4*h+Nat.log 2 e) :
    u+r≤Nat.log 2 e+3 ∧ 3*(Nat.log 2 e+3)<j-h ∧ Nat.log 2 e+3<h := by
  let s := Nat.log 2 e
  have base : 16≤s := by
    have h : 2^16<2^(s+1) := large.trans_lt (Nat.lt_pow_succ_log_self (by decide) e)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
    omega
  have growth : 32*(s+3)≤e :=
    (lantana_growth s base).trans (Nat.pow_log_le_self 2 (by omega))
  have lt : e<2^(s+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  have upper : u+r<s+4 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [show s+4=s+1+3 by omega,pow_add 2 (s+1)]
    omega
  unfold elmDistance at distance
  unfold s at *
  omega

theorem lantana_size (small : 16*q^2<2^u*e) 
    (win : 2^(u+r)≤7*p) (fac : e=p*r) (pr : 1≤r) :
    q<e ∧ 2*q+1<2^(Nat.log 2 e+3) := by
  have step : 2^u*r≤7*p := by
    rw [pow_add] at win
    exact (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=r)).le).trans win
  have pe : p≤e := by rw [fac];simpa using Nat.mul_le_mul_left p pr
  have qp : q<p := by
    rw [fac,mul_left_comm] at small
    have := Nat.mul_le_mul_left p step
    by_contra! le
    nlinarith only [small,this,Nat.pow_le_pow_left le 2,Nat.zero_le (p^2)]
  have lt := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  rw [pow_succ] at lt
  rw [pow_add]
  omega

#print axioms lantana_growth
#print axioms lantana_room
#print axioms lantana_size

end FiveSeedForest
