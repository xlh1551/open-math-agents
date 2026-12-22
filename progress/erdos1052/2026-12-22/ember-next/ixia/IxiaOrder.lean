import IxiaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ixia_unequal (H : Ixia d Y w u v L s i f) (ne : u≠L) :
    GalVal (min u L) ((1+2^v)*(d:ℤ)-1) := by
  have od := gal_unit _ H.od
  have o2 : GalVal 0 ((d:ℤ)^2) := by rw [sq];exact gal_mul od od
  have h := gal_sub (gal_scale_unit o2 u) (gal_mul (gal_scale_unit (gal_unit _ H.os) L) od)
    (by omega)
  exact gal_down h H.base (by have := H.iw;omega)

theorem ixia_equal (H : Ixia d Y w u v L s i f) (eq : u=L) :
    (1+2^v-2^L*(d:ℤ))*((1+2^v)*(d:ℤ)-1) ≡
      -(2^L*(d:ℤ)*(2^i*f+2^v*s)) [ZMOD 2^w] := by
  have h := H.base
  rw [eq] at h
  have md := (h.mul_left (1+2^v)).sub_right
    (2^L*(d:ℤ)*((1+2^v)*(d:ℤ)-1))
  have use : 2^i*(f:ℤ)+2^v*s=(1+2^v)*(s:ℤ)-1 := by rw [H.sv];ring
  rw [use]
  convert md using 1 <;> ring

theorem ixia_unit (H : Ixia d Y w u v L s i f) :
    GalVal 0 (1+2^v-2^L*(d:ℤ)) := by
  have vl := H.vl
  have vp := H.vp
  have h := (gal_one v (by omega : 1≤v)).sub
    ((gal_zero (gal_pow L) (by omega : 1≤L)).mul_right (d:ℤ))
  rw [zero_mul,sub_zero] at h
  simpa only [GalVal,pow_zero] using h

theorem ixia_tie (H : Ixia d Y w u v L s i f) (eq : u=L) :
    GalVal (L+min i v) ((1+2^v)*(d:ℤ)-1) := by
  have ir := H.ir
  have vr := H.vr
  have sum := gal_add (gal_scale_unit (gal_unit _ H.of') i)
    (gal_scale_unit (gal_unit _ H.os) v) (by omega)
  have h := gal_neg (gal_mul (gal_scale_unit (gal_unit _ H.od) L) sum)
  exact gal_odd_left (ixia_unit H) (gal_down h (ixia_equal H eq) (by have := H.iw;omega))

#print axioms ixia_unequal
#print axioms ixia_equal
#print axioms ixia_unit
#print axioms ixia_tie

end FiveSeedForest
