import EustomaHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure FoxShape (u x y b S W B : ℕ) : Prop where
  base : b=2^x
  side : S=2^y
  sum : x+y=u
  odd : u%2=1
  ow : Odd W
  full : B=b*S
  value : B=2^u
  cap : 2*W<S
  dom : S≤2*b
  two : 2≤y
  div : 2*B∣4*b^2

variable {S W : ℕ}

theorem fox_shape (time : 2*t=u+1) (ow : Odd W) (sm : 2^t*(2^k*W)<2^u) :
    ∃ x y b S, FoxShape u x y b S W (2^u) ∧ 2^t*(2^k*W)=2*b*W := by
  rw [←mul_assoc,←pow_add] at sm
  have kt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ ow.pos).trans_lt sm)
  let x := t+k-1
  let y := t-k
  have xy : x+y=u := by unfold x y;omega
  have two : 2≤y := by unfold y;omega
  have cap : 2*W<2^y := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^x))
    rw [←pow_add,xy,←mul_assoc,←pow_succ,show x+1=t+k by unfold x;omega]
    exact sm
  refine ⟨x,y,2^x,2^y,⟨rfl,rfl,xy,by omega,ow,by rw [←pow_add,xy],rfl,cap,?_,two,?_⟩,?_⟩
  · rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold x y;omega)
  · rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add,←pow_succ']
    exact pow_dvd_pow _ (by unfold x;omega)
  · rw [←mul_assoc,←pow_add,←pow_succ',show x+1=t+k by unfold x;omega]

theorem fox_sizes (H : FoxShape u x y b S W B) :
    W<b ∧ 2∣b ∧ 4∣S ∧ 4*b∣B ∧ 0<B := by
  have sm := H.cap
  have dom := H.dom
  have div : 4∣S := by rw [H.side];exact pow_dvd_pow 2 H.two
  have big : 4≤S := by rw [H.side];exact Nat.pow_le_pow_right (by decide : 0<2) H.two
  have xp : 1≤x := by by_contra! no;rw [H.base,show x=0 by omega,pow_zero] at dom;omega
  refine ⟨by omega,by rw [H.base];exact pow_dvd_pow 2 xp,div,?_,by rw [H.value];positivity⟩
  rw [H.full,mul_comm 4]
  exact Nat.mul_dvd_mul_left _ div

#print axioms fox_shape
#print axioms fox_sizes

end FiveSeedForest
