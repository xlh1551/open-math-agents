import WintergreenSelect

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_piece (H : DaffodilData j u l f D R q B k) (large : 4*f+3<l)
    (legal : Ivy (R-1)) (ab : a<b) (bl : b≤l) :
    ∃L U : ℕ,L+2^(l+1)*U=2^(l+1)*2^b ∧ L≤R*2^b ∧
      xyrisBits (15*R*2^b-L)≤xyrisBits R+6 ∧ 2^(a+1)∣U ∧
      1≤xyrisBits U ∧ b≤a+f+1+2*xyrisBits U := by
  by_cases short : b≤a+f+3
  · refine ⟨0,2^b,zero_add _,Nat.zero_le _,?_,pow_dvd_pow 2 ab,by rw [aralia_one],by rw [aralia_one];omega⟩
    rw [Nat.sub_zero,mul_comm,xyris_pow]
    have := winter_label legal H.odd
    omega
  obtain ⟨y,t,eq,lt,wide,le,loss⟩ := winter_select H large (show a+f+4≤b by omega) bl
  let c := b-t-1
  have ca : a+1≤c := by unfold c;omega
  have shift : 2^(l+1)*2^c=2^y*2^b := by rw [←pow_add,←pow_add];congr 1;unfold c;omega
  have full : 2^c*2^(t+1)=2^b := by rw [←pow_add];congr 1;unfold c;omega
  refine ⟨2^y*2^b,2^c*(2^(t+1)-1),?_,Nat.mul_le_mul_right _ le,?_,
    dvd_mul_of_dvd_left (pow_dvd_pow 2 ca) _,?_,?_⟩
  · rw [←shift,←mul_add]
    have id : 2^c+2^c*(2^(t+1)-1)=2^b := by
      rw [Nat.mul_sub,full,mul_one]
      have := Nat.pow_le_pow_right (by decide : 0<2) (show c≤b by unfold c;omega)
      omega
    rw [id]
  · rw [←Nat.sub_mul,mul_comm,xyris_pow];exact winter_loss legal H.odd le loss
  · rw [xyris_pow,aralia_ones];omega
  · rw [xyris_pow,aralia_ones];omega

#print axioms winter_piece

end FiveSeedForest
