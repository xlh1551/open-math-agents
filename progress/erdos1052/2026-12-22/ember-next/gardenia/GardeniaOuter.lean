import FernEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_first (scale : V=(4*n+1)*u+4*w) (up : 0<u) (early : 4*w≤u)
    (one : 0<A) (left : 4*A+u=2*w+(2*n+1)*g) :
    u^2<V*g := by
  subst V
  have vp : 0<(4*n+1)*u+4*w := by positivity
  have lim : u<2*w+(2*n+1)*g := by omega
  have bd := Nat.mul_lt_mul_of_pos_right lim vp
  have nz := Nat.mul_le_mul_right (n*u+w) early
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*n+1))
  nlinarith only [bd,nz]

theorem gardenia_second (scale : V=(4*n+1)*u+4*w) (near : u<4*w) (gp : 0<g)
    (one : 0<A) (left : 4*A+u=2*w+(2*n+1)*g)
    (ls : L+w=(n+1)*g) (hit : w<(n+1)*L+(2*n+1)*A) :
    u^2<V*g := by
  by_contra! fail
  have hi : (4*n+2)*u<V := by rw [scale,add_mul,add_mul];omega
  have far : (4*n+2)*g<u := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le u)
    rw [sq] at fail
    rw [mul_right_comm]
    exact (Nat.mul_lt_mul_of_pos_right hi gp).trans_le fail
  have bd : 4*A+2*L≤g := by nlinarith only [left,ls,far]
  nlinarith only [Nat.mul_le_mul_left (n+1) bd,ls,hit,one,Nat.zero_le (n*A),Nat.zero_le (n*L)]

theorem gardenia_third (scale : V=u+4*w) (wp : 0<w) (lt : 2*w<u)
    (left : 4*A+u=2*w+g) (ls : L+w=g) (hit : u-2*w<L+A) :
    u^2<V*g := by
  have bd : 5*u<5*g+6*w := by omega
  subst V
  nlinarith only [Nat.mul_lt_mul_of_pos_right bd (by omega : 0<u+4*w),
    Nat.mul_le_mul_right w (show 2*w≤u by omega),Nat.zero_le (w^2)]

theorem gardenia_fourth (scale : V+4*r=(4*n+5)*u) (far : 3*r<u)
    (rp : 0<r) (right : 4*B+u=2*r+(2*n+3)*g)
    (lp : 0<L) (ls : L+r=(n+1)*g)
    (hit : r<(n+1)*L+(2*n+3)*B) :
    u^2<V*g := by
  by_contra! fail
  have gt : g<u := by
    have uv : u<V := by rw [add_mul] at scale;omega
    by_contra! no
    nlinarith only [fail,Nat.mul_le_mul_left V no,Nat.mul_lt_mul_of_pos_right uv (show 0<u by omega)]
  have big : (4*n+4)*g≤u := by
    by_contra! lt
    have up := Nat.mul_lt_mul_of_pos_left lt (Nat.sub_pos_of_lt gt)
    rw [Nat.sub_mul,Nat.sub_mul] at up
    have lo := Nat.mul_le_mul_right u gt.le
    have hi := Nat.mul_le_mul_right ((4*n+4)*g) gt.le
    have cmp : u*u+g*((4*n+4)*g)<g*u+u*((4*n+4)*g) := by omega
    have rg : r≤(n+1)*g := by omega
    nlinarith only [fail,cmp,Nat.mul_le_mul_right g rg,congrArg (fun i => i*g) scale]
  have bd : 4*B+2*L≤g := by nlinarith only [big,ls,right]
  nlinarith only [Nat.mul_le_mul_left (n+1) bd,ls,hit,Nat.zero_le (n*B),Nat.zero_le (n*L)]

#print axioms gardenia_first
#print axioms gardenia_second
#print axioms gardenia_third
#print axioms gardenia_fourth

end FiveSeedForest
