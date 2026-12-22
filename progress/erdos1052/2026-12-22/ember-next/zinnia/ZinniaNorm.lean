import YarrowForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- The normalized equations at a cut, K = 2^i and L = 2^w. -/
structure Zinnia (u i w q C X y z : ℕ) : Prop where
  big : 9≤u
  ge : u≤ i
  wide : 0<w
  small : 2*q≤2^u
  odd : q%2=1
  child : C%2=1
  shifted : X%2=1
  yp : 0<y
  zp : 0<z
  linear : X*C+y=2^i*z
  square : X^2+4*2^u=4*2^i*y+q^2
  tail : C^2+z=q*2^w

theorem zinnia_odd (H : PeonyLower e d j h u q) (pos : 0<u) : q%2=1 := by
  have dv := dvd_mul_of_dvd_left (dvd_pow_self 2 pos.ne') ((2^j-d)^2)
  have eq := H.first
  by_contra! bad
  have := dvd_mul_of_dvd_right (show 2∣q by omega) d
  omega

theorem zinnia_norm (H : PeonyLower e d j h u q)
    (cut : YarrowCut j (2^j-d) v k n a b T C)
    (wide : u+2*b<j) (low : 9≤u) (small : 2*q≤2^u)
    (div : yarrowLow u q T=2^b*y) :
    ∃z, Zinnia u (u+b) (j-u-2*b) q C (2*2^u*T+q) y z ∧
      yarrowRest u b C q T=2^(u+2*b)*z := by
  have main := yarrow_split H cut.val
  have full : 2^j=2^(u+2*b)*2^(j-u-2*b) := by rw [←pow_add];congr 1;omega
  rw [full,mul_left_comm q] at main
  have rp : 0<yarrowRest u b C q T := by unfold yarrowRest yarrowLow;omega
  have less : C^2<q*2^(j-u-2*b) := Nat.lt_of_mul_lt_mul_left
    (show 2^(u+2*b)*C^2<2^(u+2*b)*(q*2^(j-u-2*b)) by omega)
  let z := q*2^(j-u-2*b)-C^2
  have tail : C^2+z=q*2^(j-u-2*b) := by unfold z;omega
  have rest : yarrowRest u b C q T=2^(u+2*b)*z := by
    rw [←tail,mul_add] at main
    omega
  have odd := zinnia_odd H (by omega)
  have dv : 2∣2*2^u*T := by rw [mul_assoc];exact dvd_mul_right _ _
  have yp : 0<y := by
    by_contra! no
    rw [show y=0 by omega,mul_zero] at div
    unfold yarrowLow at div
    omega
  refine ⟨z,⟨low,by omega,by omega,small,odd,cut.odd,by omega,yp,Nat.sub_pos_of_lt less,
    ?_,?_,tail⟩,rest⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0<2^b by positivity)
    rw [mul_add,←div,←mul_assoc (2^b) (2^(u+b)),←pow_add,show b+(u+b)=u+2*b by omega]
    exact rest
  · unfold yarrowLow at div
    rw [pow_add]
    nlinarith only [congrArg (fun t : ℕ => 4*2^u*t) div]

#print axioms zinnia_odd
#print axioms zinnia_norm

end FiveSeedForest
