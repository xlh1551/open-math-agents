import IxoraOffset

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem jacaranda_forbid (legal : Ivy (d-1)) (eight : d%8=1) (oq : Q%2=1)
    (large : 2*A<Q) (small : Q≤3*A)
    (hit : Q*d ≡ A [MOD 2^w]) (pos : 0<r) (top : r+1≤w)
    (link : Q*F+A=2^r*A) : False := by
  have ap : 0<A := by omega
  have qp : 0<Q := by omega
  have rp := Nat.pow_le_pow_right (by decide : 0<2) pos
  have fp : 0<F := by
    by_contra! no
    rw [show F=0 by omega,mul_zero] at link
    have := Nat.mul_le_mul_right A rp
    omega
  have two : 2≤r := by
    by_contra! low
    rw [show r=1 by omega] at link
    have := Nat.le_mul_of_pos_right Q fp
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' two
  have val : Q*F+A=4*2^m*A := by rw [link,pow_add];ring
  have mp : 0<2^m := by positivity
  have lower : 2^m≤F := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3*A by omega)
    have := Nat.mul_le_mul_right F small
    have := Nat.le_mul_of_pos_left A mp
    nlinarith only [val,‹Q*F≤3*A*F›,‹A≤2^m*A›]
  have upper : F<2*2^m := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*A))
    have := Nat.mul_le_mul_right F large.le
    nlinarith only [this,val,ap]
  let D := 2*2^m-F
  have id : D+F=2*2^m := Nat.sub_add_cancel upper.le
  have base : Q*(D+2*2^m)=A+2^(m+2)*(Q-A) := by
    rw [pow_add]
    have sub := Nat.sub_add_cancel (show A≤Q by omega)
    nlinarith only [val,congrArg (fun y : ℕ => Q*y) id,congrArg (fun y : ℕ => 2^m*y) sub]
  have ev : 2∣Q-A := by
    have eq := hit.of_dvd (pow_dvd_pow 2 (show 1≤w by omega))
    change Q*d%2=A%2 at eq
    rw [Nat.mul_mod,oq,one_mul,Nat.mod_mod] at eq
    omega
  have aux : Q*(D+2*2^m) ≡ A [MOD 2^(m+3)] := by
    rw [base,show m+3=m+2+1 by omega,pow_succ (2:ℕ) (m+2),add_comm A]
    exact Nat.add_modEq_right_iff.mpr (Nat.mul_dvd_mul_left _ ev)
  have cop := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr oq)).pow_right (m+3)
  have md := Nat.ModEq.cancel_left_of_coprime cop.symm
    ((hit.of_dvd (pow_dvd_pow 2 (by omega : m+3≤w))).trans aux.symm)
  have := iris_block legal (by omega) (by omega) md
  omega

#print axioms jacaranda_forbid

end FiveSeedForest
