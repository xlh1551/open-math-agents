import SpireaExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spirea_unit (legal : Ivy (d-1)) (dp : 0<d) (odd : Odd t)
    (main : 2^u*d^2+1 ≡ d*q [MOD 2^j]) (split : u=2*w+t)
    (scale : 2*m=u+g) (upper : q<2^m) (room : 3*w≤j)
    (gap : g+t+3≤w) : ¬q ≡ 1 [MOD 2^w] := by
  intro md
  have xp := one_lt_pow₀ (by decide : 1<(2:ℕ)) (show w≠0 by omega)
  have rem : q%2^w=1 := Eq.trans md (Nat.mod_eq_of_lt xp)
  let a := q/2^w
  have eq : q=1+a*2^w := by
    have := Nat.mod_add_div q (2^w)
    rw [rem,mul_comm (2^w)] at this
    exact this.symm
  have cap : a<2^(m-w) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^w)).mpr
    rwa [←pow_add,Nat.sub_add_cancel (by omega)]
  have sq := Nat.pow_le_pow_left cap.le 2
  rw [←pow_mul,show (m-w)*2=g+t by omega] at sq
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show t≤g+t by omega)
  have hi := Nat.pow_le_pow_right (by decide : 0<2) gap
  rw [pow_add 2 (g+t) 3] at hi
  have congr := main.of_dvd (pow_dvd_pow _ room)
  rw [eq,show u=t+w*2 by omega,pow_add 2 t,pow_mul 2 w 2,mul_comm 3 w,pow_mul 2 w 3] at congr
  exact spirea_exclude legal dp odd (by omega : 0<w) (a:=a) (by omega) congr

#print axioms spirea_unit

end FiveSeedForest
