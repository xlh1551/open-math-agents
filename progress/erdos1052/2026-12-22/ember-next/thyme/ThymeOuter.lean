import ThymeEnds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thyme_first (scale : V=(4*n+1)*u+4*w) (up : 0<u) (early : 4*w≤u)
    (one : 0<A) (left : 4*A+u=2*w+(2*n+1)*g+2) :
    u^2<V*g := by
  subst V
  have vp : 0<(4*n+1)*u+4*w := by positivity
  have lim : u<2*w+(2*n+1)*g := by omega
  have bd := Nat.mul_lt_mul_of_pos_right lim vp
  have nz := Nat.mul_le_mul_right (n*u+w) early
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*n+1))
  nlinarith only [bd,nz]

theorem thyme_second (scale : V=(4*n+1)*u+4*w) (near : u<4*w) (gp : 0<g)
    (one : 0<A) (left : 4*A+u=2*w+(2*n+1)*g+2)
    (lp : 0<L) (ls : L+w=(n+1)*g+1) (hit : w<(n+1)*L+(2*n+1)*A) :
    u^2<V*g := by
  by_contra! fail
  have hi : (4*n+2)*u<V := by rw [scale,add_mul,add_mul];omega
  have far : (4*n+2)*g<u := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le u)
    rw [sq] at fail
    rw [mul_right_comm]
    exact (Nat.mul_lt_mul_of_pos_right hi gp).trans_le fail
  have bd : 4*A+2*L≤g+3 := by nlinarith only [left,ls,far]
  have gl : 3≤g := by omega
  nlinarith only [Nat.mul_le_mul_left (n+2) bd,Nat.mul_le_mul_left n gl,ls,hit,one]

theorem thyme_third (scale : V=u+4*w) (wp : 0<w) (lt : 2*w<u)
    (left : 4*A+u=2*w+g+2) (ls : L+w=g+1) (hit : u-2*w<L+A) :
    u^2<V*g := by
  have bd : 5*u≤5*g+2+6*w := by omega
  have aux := Nat.mul_le_mul_left (7*w-1) (show 2*w+1≤u by omega)
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at aux
  have pos := Nat.mul_le_mul_right (2*w+1) (show 1≤7*w by omega)
  have cmp := Nat.mul_le_mul_right u (show 1≤7*w by omega)
  rw [one_mul] at pos cmp
  have fin : 7*w*(2*w+1)+u≤7*w*u+(2*w+1) := by omega
  subst V
  nlinarith only [fin,wp,Nat.mul_le_mul_right (u+4*w) bd,Nat.zero_le (w^2)]

theorem thyme_fourth (scale : V+4*r=(4*n+5)*u) (far : 3*r<u) (gp : 0<g)
    (rp : 0<r) (two : 0<B) (right : 4*B+u=2*r+(2*n+3)*g+2)
    (lp : 0<L) (ls : L+r=(n+1)*g+1)
    (hit : r<(n+1)*L+(2*n+3)*B) (small : B=1 → r≤(n+1)*L)
    (tiny : n=0 → B=2 → L=1 → r<6) :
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
  have bd : 4*B+2*L≤g+4 := by nlinarith only [big,ls,right]
  have high : 2≤B := by
    by_contra! low
    have aux : 2*L≤g := by omega
    nlinarith only [ls,small (by omega),Nat.mul_le_mul_left (n+1) aux,Nat.zero_le (n*L)]
  have gl : 6≤g := by omega
  have last : n*g+2*B≤4*n+4 := by
    nlinarith only [ls,hit,Nat.mul_le_mul_left (n+2) bd]
  have nl := Nat.mul_le_mul_left n gl
  have zero : n=0 := by omega
  subst n
  norm_num at ls right last hit big
  have b2 : B=2 := by omega
  have ue : u=4*g := by omega
  have lim : V≤16*g := by
    apply le_of_mul_le_mul_right _ gp
    rw [ue] at fail
    nlinarith only [fail]
  norm_num at scale
  have rg : r=g := by omega
  have := tiny rfl b2 (by omega)
  omega

#print axioms thyme_first
#print axioms thyme_second
#print axioms thyme_third
#print axioms thyme_fourth

end FiveSeedForest
