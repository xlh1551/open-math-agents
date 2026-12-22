import ImpatiensEstimate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem imp_high_estimate (sig : ImpSign k R F G) (kp : 1≤k) (time : 2*t=u+1)
    (jump : (8:ℤ)*(↑(c*p):ℤ)<2^u+(1-2^t*R)^2) :
    64*c*p≤G*2^(u+2*k) := by
  let W : ℤ := 2^(t+k)
  let V : ℤ := 2^(u+2*k)
  have big : 4≤W := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 2≤t+k by omega)
  have sq : W^2=2*V := by
    unfold W V
    rw [←pow_mul,←pow_succ',show (t+k)*2=u+2*k+1 by omega]
  have small : (4:ℤ)*2^u≤V := by
    rw [mul_comm,show (4:ℤ)=2^2 by decide,←pow_add]
    exact pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by omega : u+2≤u+2*k)
  have est : 8*((2:ℤ)^u+(1-2^t*R)^2)≤G*V := by
    rcases sig with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
    · rw [←pow_add]
      change 8*((2:ℤ)^u+(1-W)^2)≤(↑(18:ℕ):ℤ)*V
      push_cast
      nlinarith only [big,sq,small]
    rw [mul_neg,←pow_add]
    change 8*((2:ℤ)^u+(1- -W)^2)≤(↑(27:ℕ):ℤ)*V
    push_cast
    nlinarith only [big,sq,small,sq_nonneg (W-4)]
  have le : (64:ℤ)*(↑(c*p):ℤ)≤G*V := by linarith only [est,jump]
  rw [mul_assoc]
  unfold V at le
  exact_mod_cast le

#print axioms imp_high_estimate

end FiveSeedForest
