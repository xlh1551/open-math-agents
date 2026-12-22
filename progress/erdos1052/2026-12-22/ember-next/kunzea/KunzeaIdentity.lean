import KunzeaOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kunzea_balance (H : Kunzea d Y w u v L s i f x t) :
    (1+2^v)^3*((x:ℤ)+1+2^v) ≡
    ((1+2^v)*(d:ℤ)-1)*((1+2^v)*(d:ℤ)+1)+(((1:ℤ)+2^v)^2-1)^2-
    2^t*(s:ℤ)*(1+2^v)^2*d [ZMOD 2^(w-u)] := by
  let A : ℤ := 1+2^v
  have hit := (H.hit.mul_left (A^2)).add_right (A^4-2*A^2)
  unfold A at hit
  convert hit using 1 <;> ring

theorem kunzea_one (H : Kunzea d Y w u v L s i f x t) :
    GalVal (u+1) (((1+2^v)*(d:ℤ)-1)*((1+2^v)*(d:ℤ)+1)) := by
  have ur := H.ur
  have h := (gal_zero H.ord (by omega : 2≤u)).add_right 2
  have g : GalVal 1 ((1+2^v)*(d:ℤ)+1) := by
    unfold GalVal
    rw [show (1+2^v)*(d:ℤ)-1+2=(1+2^v)*(d:ℤ)+1 by ring,zero_add] at h
    exact h
  exact gal_mul H.ord g

theorem kunzea_two (vp : 4≤v) : GalVal (2*v+2) ((((1:ℤ)+2^v)^2-1)^2) := by
  have p := gal_add_of_lt (gal_pow 1) (gal_pow v) (by omega)
  rw [pow_one] at p
  have ord : GalVal (v+1) (((1:ℤ)+2^v)^2-1) := by
    convert gal_scale p v using 1
    ring
  rw [sq,show 2*v+2=v+1+(v+1) by omega]
  exact gal_mul ord ord

theorem kunzea_three (H : Kunzea d Y w u v L s i f x t) :
    GalVal t (2^t*(s:ℤ)*(1+2^v)^2*d) := by
  have h := joyweed_mul H.vp
  have a : GalVal 0 (((1:ℤ)+2^v)^2) := by rw [sq];exact gal_mul h h
  exact gal_mul (gal_mul (gal_scale_unit (gal_unit _ H.os) t) a) (gal_unit _ H.od)

theorem kunzea_visible (H : Kunzea d Y w u v L s i f x t) (ord : GalVal k
    (((1+2^v)*(d:ℤ)-1)*((1+2^v)*(d:ℤ)+1)+(((1:ℤ)+2^v)^2-1)^2-
      2^t*(s:ℤ)*(1+2^v)^2*d)) (lt : k<w-u) : k%4=1 := by
  have h := joyweed_mul H.vp
  have a : GalVal 0 (((1:ℤ)+2^v)^3) := by
    rw [pow_succ,sq];exact gal_mul (gal_mul h h) h
  have val := gal_odd_left a (gal_down ord (kunzea_balance H) lt)
  obtain ⟨b,br,hb⟩ := kunzea_word H.cut.ix H.vp H.vr (kunzea_order H).2
  rwa [gal_unique val hb]

#print axioms kunzea_balance
#print axioms kunzea_one
#print axioms kunzea_two
#print axioms kunzea_three
#print axioms kunzea_visible

end FiveSeedForest
