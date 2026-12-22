import ElderData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem elder_size (ht : 2*t=u+1) :
    (2:ℤ)^u+(1-2^t*r)^2≤(2:ℤ)^u*(3*r^2+4) := by
  have pw : ((2:ℤ)^t)^2=2*2^u := by rw [←pow_mul,mul_comm t,ht,pow_succ']
  have low : (1:ℤ)≤2^u := one_le_pow₀ (by decide)
  nlinarith only [sq_nonneg (2^t*r+2),congrArg (fun z : ℤ => z*r^2) pw,low]

theorem elder_small (H : ElderData e d j u t q) (sm : |r|≤180) :
    (2:ℤ)^u+(1-2^t*r)^2<e := by
  have le : 2^(u+16)≤e := (Nat.pow_le_pow_right (by decide : 0<2) H.below).trans
    (Nat.pow_log_le_self 2 (show e≠0 by have := H.small;omega))
  have up : (2:ℤ)^(u+16)≤e := by exact_mod_cast le
  have ht := H.time
  have hu := H.positive
  have pw : ((2:ℤ)^t)^2=2*2^u := by rw [←pow_mul,mul_comm t,ht,pow_succ']
  have tu := crocus_pow (by omega : t≤u)
  have low : (1:ℤ)≤2^u := one_le_pow₀ (by decide)
  have lim := abs_le.mp sm
  have sq : r^2≤32400 := by nlinarith
  rw [pow_add] at up
  nlinarith only [up,tu,low,mul_le_mul_of_nonneg_left sq (by positivity : (0:ℤ)≤2^u),
    mul_le_mul_of_nonneg_left lim.1 (by positivity : (0:ℤ)≤2^t),
    congrArg (fun z : ℤ => z*r^2) pw]

theorem elder_nonzero (H : ElderData e d j u t q)
    (eq : (q:ℤ)=2^u+(1-2^t*r)^2) : r≠0 := by
  intro zero
  rw [zero,mul_zero,sub_zero,one_pow,add_comm] at eq
  exact H.off (by exact_mod_cast eq)

#print axioms elder_size
#print axioms elder_small
#print axioms elder_nonzero

end FiveSeedForest
