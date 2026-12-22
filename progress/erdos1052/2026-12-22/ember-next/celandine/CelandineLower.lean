import BorageResonance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem celandine_x (H : Aconite D Y p w u v t n z)
    (uv : u=2*v-1) (tv : t+1=2^(v-1)+2^v*a)
    (av : a=2^i*c) (co : c%2=1) (sm : i<v-1) :
    (v+i)%4=0 := by
  have vp := H.vp
  obtain ⟨X,_,leg,md⟩ := borage_x H
  have aux := md.add_right 1
  rw [tv,show u-v=v-1 by omega,add_right_comm X,add_comm (2^(v-1)),av,←mul_assoc,←pow_add] at aux
  have red := (Nat.ModEq.add_right_cancel' (2^(v-1)) aux).of_dvd
    (pow_dvd_pow 2 (show v+i+1≤u by omega))
  exact aconite_ones leg (red.trans (borage_low co))

theorem celandine_divide (leg : Ivy Y) (pos : 1≤u) (small : r<2^(u-1))
    (sum : Y+2^u*q=r+2^u*b) :
    ∃ x, Ivy x ∧ x+q=b := by
  have pw : 2^u=2^(u-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel pos]
  have aux := congrArg (· / 2^(u-1)) sum
  rw [pw,mul_assoc,mul_assoc (2^(u-1)) 2 b,Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small] at aux
  change Y/2^(u-1)+2*q=0+2*b at aux
  generalize div : Y/2^(u-1)=y at aux
  have read : Y/2^(u-1)=2*(b-q) := by rw [div];omega
  exact ⟨b-q,lantana_cut leg read,by omega⟩

#print axioms celandine_x
#print axioms celandine_divide

end FiveSeedForest
