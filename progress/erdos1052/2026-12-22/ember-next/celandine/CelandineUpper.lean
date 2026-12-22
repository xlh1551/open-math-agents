import CelandineLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem celandine_y (H : Aconite D Y p w u v t n z)
    (uv : u=2*v-1) (tv : t+1=2^(v-1)+2^v*a)
    (av : a=2^i*c) (co : c%2=1) (sm : i<v-1) :
    (i+1)%4=0 := by
  have vp := H.vp
  have room := H.room
  have un := aconite_width H
  have vw : u≤w := H.le
  obtain ⟨b,eq⟩ := H.high
  have id : 2^v*t+2^v=2^u*(1+2*a) := by
    have pow : 2^u=2^v*2^(v-1) := by rw [←pow_add];congr 1;omega
    have pv : 2^v=2^(v-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    rw [←mul_add_one,tv,pow]
    rw [pv];ring
  have sum : Y+2^u*(1+2*a)=2^v-1+2^u*(2^(w-u)*b) := by
    rw [←id,←mul_assoc,←pow_add,Nat.add_sub_of_le vw]
    have pos : 0<2^v := by positivity
    omega
  have small := Nat.pow_le_pow_right (by decide : 0<2) (show v≤u-1 by omega)
  have pos : 0<2^v := by positivity
  obtain ⟨x,ix,xv⟩ := celandine_divide H.iy (by omega : 1≤u) (by omega : 2^v-1<2^(u-1)) sum
  have right := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show i+1+1≤w-u by omega)) b
  rw [←xv,←add_assoc,av,←mul_assoc,←pow_succ'] at right
  apply aconite_ones ix
  apply (borage_low (k:=i+1) co).add_right_cancel
  rw [←mul_two (2^(i+1)),←pow_succ]
  exact right.modEq_zero_nat.trans (dvd_refl _).zero_modEq_nat

#print axioms celandine_y

end FiveSeedForest
