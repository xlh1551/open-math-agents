import LantanaError

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_high (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (room : a<j) (start : 1≤v) (stop : v<b) (endbit : b≤a)
    (shape : k+2=m+2*v) (bnd : b≤k+2) (cc : C=2^(k+2-b))
    (form : q=C+2^m*(2^v-1)^2)
    (mp : 0<M) (scale : M*(2^a)^2=2^j*2^k)
    (eq : 2^j*q=M*D^2+(C+q*D)) (dhi : D<2*2^a)
    (cle : C≤2^a) (tiny : (2*q+1)*2^v<2^(a-b)) : (b-v)%4=0 := by
  let Y := 2^(a+1-v)
  let Z := 2^(a-b)
  let N := Y*(2^v-1)
  have cp : 0<C := by rw [cc];positivity
  have base : 2^v*Y=2*2^a := by
    unfold Y
    rw [←pow_add,Nat.add_sub_of_le (show v≤a+1 by omega),pow_succ']
  have base' : N+Y=2*2^a := by
    unfold N
    rw [←base,mul_comm (2^v),←mul_add_one,Nat.sub_add_cancel (show 1≤2^v from (show 0<2^v by positivity))]
  have mid : q*(2^a)^2=C*(2^a)^2+2^k*N^2 := by
    have id : 2^m*(2^a)^2=2^k*Y^2 := by
      unfold Y
      rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
      congr 1
      omega
    rw [form,add_mul,mul_right_comm (2^m),id]
    unfold N
    ring
  have endz : 4*2^k*Z=C*2^a := by
    unfold Z
    rw [cc,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,←pow_add]
    congr 1
    omega
  have id := lantana_transfer (by positivity) scale mid endz
  have zle : Z≤Y := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have yle : Y≤2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have err := lantana_error (by positivity) dhi cle base tiny
  obtain ⟨lt,gt⟩ := lantana_square mp zle yle base' err (eq.symm.trans id) cp
  apply lantana_gap legal dp sum room start stop.le endbit
  · change 2*2^a+Z≤D+Y;omega
  change D+Y<2*2^a+2*Z;omega

#print axioms lantana_high

end FiveSeedForest
