import IrisExponents

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_left (up : 0<u) (gp : 3≤g)
    (one : 0<A) (sum : A+C=(n+1)*g)
    (left : 4*A+u=2*w+(2*n+1)*g)
    (lo : w<A+C) (far : 3≤w → 3*w+3≤u → 2*w<A+C+2*A) :
    u^2<((3*n+2)*u+3*w)*g := by
  by_cases mid : u≤3*w+2
  · exact iris_middle up gp (le_refl _) (by omega) mid
  have bound : u<(3*n+2)*g := by
    rw [add_mul,mul_assoc]
    rw [add_mul,mul_assoc,one_mul] at left
    rw [add_mul,one_mul] at sum
    by_cases small : w≤2
    · omega
    have := far (by omega) (by omega)
    omega
  nlinarith only [Nat.mul_lt_mul_of_pos_right bound up,Nat.zero_le (w*g)]

theorem iris_right (up : 0<u) (gp : 3≤g) (wu : w≤u) (mw : u-w≤w)
    (two : 0<C) (sum : A+C=(n+1)*g)
    (right : 4*C+2*w=u+(2*n+3)*g)
    (lo : u-w<A+C) (far : 3≤u-w → 3*(u-w)+3≤u → 2*(u-w)<A+C+2*C) :
    u^2<((3*n+2)*u+3*w)*g := by
  by_cases mid : u≤3*(u-w)+2
  · exact iris_middle up gp mw (by omega) mid
  have bound : u<(3*n+4)*g := by
    rw [add_mul,mul_assoc]
    rw [add_mul,mul_assoc] at right
    rw [add_mul,one_mul] at sum
    by_cases small : u-w≤2
    · omega
    have := far (by omega) (by omega)
    omega
  nlinarith only [Nat.mul_lt_mul_of_pos_right bound up,
    Nat.mul_le_mul_right g (by omega : 2*u≤3*w)]

theorem iris_regions {x y z : ℤ} (S : RoseState u q w x y) (oq : Odd q)
    (legal : Ivy (d-1)) (dp : 0<d) (inv : q*d ≡ 1 [MOD 2^u])
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (xp : 0<x) (zp : 0<z)
    (xa : x.natAbs<2^A) (zc : z.natAbs<2^C) (wu : w<u)
    (one : 0<A) (two : 0<C) (gp : 3≤g)
    (left : 4*A+u=2*w+(2*n+1)*g) (right : 4*C+2*w=u+(2*n+3)*g) :
    u^2<((3*n+2)*u+3*w)*g := by
  have sum : A+C=(n+1)*g := by nlinarith only [left,right]
  obtain ⟨t,⟨_,T⟩|⟨mw,T⟩⟩ := iris_terminal S wu.le oq id xp zp
  · obtain ⟨lo,far⟩ := iris_exponents T legal dp oq inv xa zc
    exact iris_left (by omega) gp one sum left lo far
  obtain ⟨lo,far⟩ := iris_exponents T legal dp oq inv zc xa
  rw [add_comm C A] at lo far
  exact iris_right (by omega) gp wu.le mw two sum right lo far

#print axioms iris_left
#print axioms iris_right
#print axioms iris_regions

end FiveSeedForest
