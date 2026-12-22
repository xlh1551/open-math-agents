import JoyweedSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem joyweed_expand (H : Joyweed d Y w u v L s i f r x p) (pr : p<r) :
    (1+2^v)^2*((x:ℤ)+1-2^p+2^r) ≡
    (1-(s:ℤ)+2^(v+1)) + 2^p*(1+2^v)*((d:ℤ)^2-(1+2^v)) [ZMOD 2^(v+p+1)] := by
  have rv := H.cut.rv
  have ll := H.ll
  have iw := H.iw
  let A := (1:ℤ)+2^v
  let Z := A*(d:ℤ)-1
  let l := v+p+1
  have hit := gal_reduce H.hit (by unfold l;omega : l≤w-L)
  have hV := gal_zero (gal_mul (gal_pow v) (gal_pow v)) (by unfold l;omega : l≤v+v)
  have hZ : Z ≡ 0 [ZMOD 2^l] := gal_zero H.ord (by unfold l;omega)
  have hR := gal_zero (gal_mul (gal_pow r) (gal_pow v)) (by unfold l;omega : l≤r+v)
  have err := (hV.sub (hZ.mul_left (s:ℤ))).add (hR.mul_right A)
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at err
  have md := (hit.mul_left A).add_right (A^2*(1-2^p)+2^r*A*2^v)
  rw [pow_succ (2:ℤ) v]
  have zero := err.add_left
    ((1-(s:ℤ)+2^v*2)+2^p*(1+2^v)*((d:ℤ)^2-(1+2^v)))
  rw [add_zero] at zero
  refine Int.ModEq.trans ?_ zero
  unfold Z A
  unfold A at md
  convert md using 1 <;> ring

#print axioms joyweed_expand

end FiveSeedForest
