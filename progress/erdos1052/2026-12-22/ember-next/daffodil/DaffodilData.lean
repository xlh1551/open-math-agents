import DaffodilInternal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure DaffodilData (j u l f D R q B k : ℕ) : Prop where
  eq : 2^u*D^2+q*D+k=B*2^j
  comp : D+R=2^l
  odd : R%2=1
  pos : 0<D
  floor : 2^(l-f-1)≤D
  oq : q%2=1
  small : q≤2^f
  kp : 0<k
  cap : k≤2^(2*f)
  width : j+f=u+2*l

theorem daffodil_square (H : DaffodilData j u l f D R q B k)
    (large : 2*f+1<l) (split : j=u+n) :
    ∃ δ : ℕ, 0<δ ∧ δ≤2^(l+f+1) ∧ D^2+δ=B*2^n := by
  have full := H.eq
  rw [add_assoc,split,pow_add 2 u,mul_left_comm B] at full
  have dv : 2^u∣q*D+k := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right (2^u) (D^2))).mpr
    rw [full];exact dvd_mul_right _ _
  obtain ⟨δ,hδ⟩ := dv
  rw [hδ,←mul_add] at full
  have hit := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^u) full
  have pos : 0<δ := by
    by_contra! no
    rw [show δ=0 by omega,mul_zero] at hδ
    have := H.kp
    omega
  refine ⟨δ,pos,?_,hit⟩
  have qd := Nat.mul_le_mul H.small (show D≤2^l by have := H.comp;omega)
  rw [←pow_add,add_comm f l] at qd
  have low := H.cap.trans (Nat.pow_le_pow_right (by decide) (by omega : 2*f≤l+f))
  have := Nat.le_mul_of_pos_left δ (by positivity : 0<2^u)
  rw [pow_succ];omega

theorem daffodil_ones (H : DaffodilData j u l f D R q B k) :
    2*l≤xyrisBits D*(xyrisBits D+1)+4*f+2 := by
  by_cases small : l≤2*f+1
  · omega
  obtain ⟨δ,dp,dc,sq⟩ := daffodil_square H (by omega) (show j=u+(2*l-f) by
    have := H.width;omega)
  have bp : 0<B := by by_contra! no;rw [show B=0 by omega,zero_mul] at sq;omega
  have count := xyris_ones bp (2*l-f)
  rw [←sq,show D^2+δ-1=D^2+(δ-1) by omega] at count
  have := xyris_upper (show δ-1<2^(l+f+1) by omega)
  have add := xyris_add (D^2) (δ-1)
  have high := xyris_square D
  omega

#print axioms daffodil_square
#print axioms daffodil_ones

end FiveSeedForest
