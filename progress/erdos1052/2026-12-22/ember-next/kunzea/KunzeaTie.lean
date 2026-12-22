import KunzeaIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kunzea_tie (H : Kunzea d Y w u v L s i f x t) : t=2*v+2 := by
  have tr := H.tr
  have vr := H.vr
  have vp := H.vp
  have hu := (kunzea_size H).1
  have room := H.room
  by_contra! no
  have first := gal_add (kunzea_one H) (kunzea_two H.vp) (by omega)
  have ord := gal_sub first (kunzea_three H) (by omega)
  have := kunzea_visible H ord (by omega)
  omega

theorem kunzea_tail (H : Kunzea d Y w u v L s i f x t) :
    GalVal (t+i) (2^t*((1:ℤ)+2^v)*((s:ℤ)-1)) ∧
      GalVal (t+u) (2^t*(s:ℤ)*(1+2^v)*((1+2^v)*(d:ℤ)-1)) := by
  have h := joyweed_mul H.vp
  constructor
  · have ord := gal_scale_unit (gal_unit _ H.of') i
    rw [H.sv,add_sub_cancel_left]
    exact gal_mul (gal_scale_unit h t) ord
  exact gal_mul (gal_mul (gal_scale_unit (gal_unit _ H.os) t) h) H.ord

theorem kunzea_expand (H : Kunzea d Y w u v L s i f x t) :
    ((1+2^v)*(d:ℤ)-1)*((1+2^v)*(d:ℤ)+1)+(((1:ℤ)+2^v)^2-1)^2-
      2^t*(s:ℤ)*(1+2^v)^2*d =
    (((1+2^v)*(d:ℤ)-1)*((1+2^v)*(d:ℤ)+1)-
      2^t*(s:ℤ)*(1+2^v)*((1+2^v)*(d:ℤ)-1)) +
      2^(4*v)-2^t*((1:ℤ)+2^v)*((s:ℤ)-1) := by
  have p : (2:ℤ)^t=(2^v)^2*4 := by
    rw [kunzea_tie H,pow_add,mul_comm 2 v,pow_mul];ring
  rw [p,mul_comm 4 v,pow_mul]
  ring

theorem kunzea_false (H : Kunzea d Y w u v L s i f x t) : False := by
  obtain ⟨hu,ne⟩ := kunzea_size H
  have ir := H.ir
  have tr := H.tr
  have vr := H.vr
  have ur := H.ur
  have room := H.room
  have tie := kunzea_tie H
  obtain ⟨small,error⟩ := kunzea_tail H
  have first := gal_sub (kunzea_one H) error (by omega)
  have combined := gal_add first (gal_pow (4*v)) (by omega)
  have ord := gal_sub combined small (by omega)
  rw [←kunzea_expand H] at ord
  have := kunzea_visible H ord (by omega)
  omega

#print axioms kunzea_tie
#print axioms kunzea_tail
#print axioms kunzea_expand
#print axioms kunzea_false

end FiveSeedForest
