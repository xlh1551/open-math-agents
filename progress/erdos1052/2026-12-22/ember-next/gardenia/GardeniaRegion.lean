import GardeniaOuter

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_regions {x y z : ℤ} (H : RoseState u q w x y) (oq : Odd q)
    (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u]) (id : (q:ℤ)*x-y=(2:ℤ)^w*z)
    (xa : x.natAbs<2^A) (zb : z.natAbs<2^B) (start : n=0 → y= -1)
    (xp : 0<x) (wu : w<u) (scale : V=(4*n+1)*u+4*w)
    (one : 0<A) (two : 0<B) (lo : min w (u-w)<A+B)
    (left : 4*A+u=2*w+(2*n+1)*g)
    (right : 4*B+2*w=u+(2*n+3)*g) :
    u^2<V*g := by
  have sum : A+B=(n+1)*g := by nlinarith only [left,right]
  have gp : 0<g := by by_contra! h;rw [show g=0 by omega,mul_zero] at sum;omega
  by_cases early : 4*w≤u
  · exact gardenia_first scale (by omega) early one left
  by_cases far : 3*w<u
  · rcases thyme_left H oq rev id xa zb (by omega) (by omega) (Or.inr far) start with hit|bad
    · rw [min_eq_left (by omega : w≤u-2*w)] at hit
      exact gardenia_second scale (by omega) gp one left (by omega) hit
    have := bad.2.2
    omega
  by_cases late : 3*(u-w)<u
  · have t := thyme_right H oq rev id xa zb (r:=u-w) (by omega) late (by omega) rfl
    have rs : V+4*(u-w)=(4*n+5)*u := by rw [scale,add_mul,add_mul];omega
    exact gardenia_fourth rs late (by omega) (by omega)
      (by omega) (by omega) t.1
  by_cases mid : 0<n ∨ u≤2*w
  · exact thyme_middle (by omega) gp scale (by omega) mid (by omega) (by omega)
  have zero : n=0 := by omega
  rcases thyme_left H oq rev id xa zb (by omega) (by omega) (Or.inl zero) start with hit|bad
  · rw [min_eq_right (by omega : u-2*w≤w)] at hit
    subst n
    norm_num at hit left sum scale
    exact gardenia_third scale (by omega) (by omega) left (by omega) hit
  have := bad.2.2
  omega

#print axioms gardenia_regions

end FiveSeedForest
