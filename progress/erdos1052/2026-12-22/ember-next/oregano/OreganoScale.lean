import OreganoDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_log (sw : 4*Nat.log 2 p+5≤w) : (16*p^4)^2≤64*(2^w)^2 := by
  have h := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le 4
  rw [←pow_mul] at h
  have t := h.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : (Nat.log 2 p+1)*4≤w-1))
  have eq : 2^w=2*2^(w-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤w)]
  have le : 16*p^4≤8*2^w := by rw [eq];omega
  have hit := Nat.pow_le_pow_left le 2
  rw [mul_pow 8] at hit
  exact hit

theorem oregano_scale_index (len : p=2*n+1) (fac : e=p*v)
    (bound : 2^v≤(64*(2^w)^2)^(9*((n+1)/2+1))) :
    e≤(6+2*w)*tansyLift p := by
  rw [show (64:ℕ)=2^6 by decide,←pow_mul,←pow_add,←pow_mul] at bound
  have hv := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  unfold tansyLift
  rw [show (p+5)/4=(n+1)/2+1 by omega]
  exact fac.le.trans ((Nat.mul_le_mul_left p hv).trans_eq (by ring))

#print axioms oregano_log
#print axioms oregano_scale_index

end FiveSeedForest
