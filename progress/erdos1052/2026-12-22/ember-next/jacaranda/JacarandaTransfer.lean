import JacarandaLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem jacaranda_transfer (inv : q*d ≡ 1 [MOD 2^w])
    (md : q+e*k ≡ C [MOD 2^w]) (res : A*e ≡ c [MOD 2^w])
    (large : c*k≤A*C) : (A*C-c*k)*d ≡ A [MOD 2^w] := by
  have mul := md.mul_left A
  rw [mul_add,←mul_assoc A e k] at mul
  have eq := ((res.symm.mul_right k).add_left (A*q)).trans mul
  have key : A*q ≡ A*C-c*k [MOD 2^w] := by
    apply Nat.ModEq.add_right_cancel' (c*k)
    rw [Nat.sub_add_cancel large]
    exact eq
  have hit := (key.symm.mul_right d)
  rw [mul_assoc A] at hit
  exact hit.trans (by simpa only [mul_one] using inv.mul_left A)

theorem jacaranda_gain (path : QuillPath d) (legal : Ivy (d-1)) (eight : d%8=1)
    (odd : A%2=1) (large : 2*A<Q) (small : Q≤3*A) (md : Q*d ≡ A [MOD 2^w])
    (sp : 0<s) (wide : s≤2*w) :
    18*Nat.log 2 s≤447+5*Nat.log 2 A := by
  have cap : Q<2^(Nat.log 2 A+3) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) A
    rw [pow_add]
    omega
  have oq : Q%2=1 := by
    have eq := md.of_dvd (pow_dvd_pow 2 (show 1≤w by omega))
    change Q*d%2=A%2 at eq
    rw [Nat.mul_mod,show d%2=1 by omega,mul_one,Nat.mod_mod] at eq
    omega
  have bd := jacaranda_bound path legal eight oq large small cap md
  have := jacaranda_log bd sp wide
  omega

#print axioms jacaranda_transfer
#print axioms jacaranda_gain

end FiveSeedForest
