import DaffodilDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_short (big : 524599≤e) (near : 223*u<e)
    (gap : 16384*g≤e) (bd : e≤2*N*(N+1)+6*u+3*g+4) :
    12*e<25*N^2 := by
  by_contra! small
  have size : 500*N≤e := by
    by_contra! no
    nlinarith only [Nat.mul_le_mul_left e big,small,Nat.pow_le_pow_left no.le 2,big]
  nlinarith only [small,size,near,gap,bd,big]

theorem daffodil_long (big : 524599≤e) (near : 223*u<e)
    (gap : 16384*g≤e) (low : 3≤g) (quad : 2*u^2<(3*e+u)*g)
    (bd : e≤10*u+7*g+12+2*u*r+2*(g+6)*r+8*r^2) :
    e<12*g*r^2 := by
  by_contra! large
  have up : 100*u^2≤151*e*g := by
    nlinarith only [quad,Nat.mul_le_mul_right g (show 50*u≤e by omega)]
  have cross : 200*u*r≤71*e := by
    by_contra! no
    nlinarith only [Nat.mul_le_mul_right (r^2) up,Nat.mul_le_mul_left e large,
      Nat.pow_le_pow_left no.le 2,Nat.mul_le_mul_left e big,big]
  have other : 400*g*r≤e := by
    by_contra! no
    nlinarith only [Nat.mul_le_mul_left g large,Nat.mul_le_mul_left e gap,
      Nat.pow_le_pow_left no.le 2,Nat.mul_le_mul_left e big,big]
  have sqr : 36*r^2≤e := by
    nlinarith only [Nat.mul_le_mul_right (r^2) low,large]
  have const : 20*(10*u+7*g+12)<e := by omega
  nlinarith only [cross,other,sqr,const,bd,Nat.mul_le_mul_right r low,big]

theorem daffodil_scale (big : 524599≤e) (dist : u=elmDistance e (2*j))
    (high : h≤j) (gval : g=e+4-4*h) (near : 223*u<e)
    (gap : 16384*g≤e) (low : 3≤g) (quad : 2*u^2<(3*e+u)*g)
    (jl : l=j-h+1) (scale : 2*f=u+g)
    (ones : 2*l≤N*(N+1)+4*f+2) (zeros : l≤4*f+3+(f+3)*r+2*r^2) :
    12*e<25*N^2 ∧ e<12*g*r^2 := by
  unfold elmDistance at dist
  have below : e+g≤4*l+2*u := by omega
  refine ⟨daffodil_short big near gap ?_,daffodil_long big near gap low quad ?_⟩
  · nlinarith only [scale,ones,below]
  · nlinarith only [scale,zeros,below,congrArg (fun t : ℕ => t*r) scale]

#print axioms daffodil_short
#print axioms daffodil_long
#print axioms daffodil_scale

end FiveSeedForest
