import WintergreenRaw

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_long (big : 524599≤e) (near : 223*u<e)
    (gap : 16384*g≤e) (low : 3≤g) (quad : 2*u^2<(3*e+u)*g)
    (tight : g=3 → u^2≤3*e+9*u)
    (bd : 4*e+60≤8*r^2+(u+g+100)*r+43*u+31*g) : e<g*r^2 := by
  by_contra! large
  have sqr : 3*r^2≤e := by
    nlinarith only [Nat.mul_le_mul_right (r^2) low,large]
  have size : 1250*r≤e := by
    by_contra! no
    nlinarith only [Nat.mul_le_mul_left e big,sqr,Nat.pow_le_pow_left no.le 2,big]
  have other : 128*g*r≤e := by
    by_contra! no
    nlinarith only [Nat.mul_le_mul_left g large,Nat.mul_le_mul_left e gap,
      Nat.pow_le_pow_left (show e+1≤128*g*r by omega) 2,big]
  by_cases last : g=3
  · have up : 100*u^2≤305*e := by have := tight last;omega
    have cross : 100*u*r≤101*e := by
      by_contra! no
      nlinarith only [Nat.mul_le_mul_right (r^2) up,Nat.mul_le_mul_left e sqr,
        Nat.pow_le_pow_left no.le 2,Nat.mul_le_mul_left e big,big]
    nlinarith only [cross,other,sqr,size,near,gap,bd,big]
  have sqr' : 4*r^2≤e := by
    nlinarith only [Nat.mul_le_mul_right (r^2) (show 4≤g by omega),large]
  have up : 100*u^2≤151*e*g := by
    nlinarith only [quad,Nat.mul_le_mul_right g (show 50*u≤e by omega)]
  have cross : 100*u*r≤123*e := by
    by_contra! no
    nlinarith only [Nat.mul_le_mul_right (r^2) up,Nat.mul_le_mul_left e large,
      Nat.pow_le_pow_left no.le 2,Nat.mul_le_mul_left e big,big]
  nlinarith only [cross,other,sqr',size,near,gap,bd,big]

theorem winter_scale (dist : u=elmDistance e (2*j))
    (high : h≤j) (gval : g=e+4-4*h) (gp : 3≤g) (jl : l=j-h+1) (scale : 2*f=u+g)
    (raw : 8*l+30≤4*r^2+(f+50)*r+35*f) :
    4*e+60≤8*r^2+(u+g+100)*r+43*u+31*g := by
  unfold elmDistance at dist
  have below : e+g≤4*l+2*u := by omega
  nlinarith only [scale,raw,below,congrArg (fun t : ℕ => t*r) scale]

#print axioms winter_long
#print axioms winter_scale

end FiveSeedForest
