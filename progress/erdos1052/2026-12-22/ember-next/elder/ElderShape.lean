import ElderUnique

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure ElderShape (u j x y b S R B C : ℕ) : Prop where
  base : b=2^x
  side : S=2^y
  sum : x+y=u
  ou : u%2=1
  orr : R%2=1
  full : B=b*S
  value : B=2^u
  scale : C=4*b*B
  cap : 4*R^2<S
  div : 2*B∣4*b^2
  wide : 3+x+u+u≤j

theorem elder_shape (H : ElderData e d j u t q)
    (pos : R%2=1) (sm : 4*(2^k*R)^2<2^t) :
    ∃ x y b S C, ElderShape u j x y b S R (2^u) C ∧ 2^t*(2^k*R)=2*b*R := by
  have ht := H.time
  have rp : 0<R := by omega
  have step : 2^(2*k+2)<2^t := by
    rw [mul_pow,←pow_mul,mul_comm k 2] at sm
    rw [pow_add,mul_comm]
    have := Nat.le_mul_of_pos_right (2^(2*k)) (show 0<R^2 by positivity)
    omega
  have kt := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp step
  let x := t+k-1
  let y := t-k
  have xy : x+y=u := by unfold x y;omega
  have cap : 4*R^2<2^y := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^k))
    rw [←pow_add,show k+y=t by unfold y;omega]
    have p := Nat.le_self_pow (by decide : 2≠0) (2^k)
    rw [mul_pow] at sm
    nlinarith only [sm,Nat.mul_le_mul_right (R^2) p]
  refine ⟨x,y,2^x,2^y,4*2^x*2^u,⟨rfl,rfl,xy,by omega,pos,by rw [←pow_add,xy],
    rfl,rfl,cap,?_,?_⟩,?_⟩
  · rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add,←pow_succ']
    exact pow_dvd_pow _ (by unfold x;omega)
  · have := H.wide;omega
  · rw [←mul_assoc,←pow_add,←pow_succ',show x+1=t+k by unfold x;omega]

#print axioms elder_shape

end FiveSeedForest
