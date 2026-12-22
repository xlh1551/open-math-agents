import GentianPieces

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure HbTerminal (u g q n w m J A C a b T : ℕ) : Prop where
  raw : IrisTerminal u q m a b T
  xa : a<2^A
  zb : b<2^C
  one : 0<A
  two : 0<C
  side : (w=m ∧ J=(2*n+1)*g) ∨ (w+m=u ∧ J=(2*n+3)*g)
  half : 2*m≤u
  grade : 4*A+u=2*m+J
  total : A+C=(n+1)*g
  small : m<(n+1)*g
  far : 3≤m → 3*m+3≤u → u+2*m<J+2*((n+1)*g)

theorem hb_terminal {x y z : ℤ} (S : RoseState u q w x y) (oq : Odd q)
    (legal : Ivy (d-1)) (dp : 0<d) (inv : q*d ≡ 1 [MOD 2^u])
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (xp : 0<x) (zp : 0<z)
    (xa : x.natAbs<2^A) (zc : z.natAbs<2^C) (wu : w<u)
    (one : 0<A) (two : 0<C)
    (left : 4*A+u=2*w+(2*n+1)*g) (right : 4*C+2*w=u+(2*n+3)*g) :
    ∃ m J A C a b T, HbTerminal u g q n w m J A C a b T := by
  have sum : A+C=(n+1)*g := by nlinarith only [left,right]
  obtain ⟨t,⟨mw,h⟩|⟨mw,h⟩⟩ := iris_terminal S wu.le oq id xp zp
  · obtain ⟨lo,far⟩ := iris_exponents h legal dp oq inv xa zc
    refine ⟨w,(2*n+1)*g,A,C,_,_,t,h,xa,zc,one,two,.inl ⟨rfl,rfl⟩,
      by omega,left,sum,by omega,fun big cut => ?_⟩
    have := far big cut
    omega
  obtain ⟨lo,far⟩ := iris_exponents h legal dp oq inv zc xa
  refine ⟨u-w,(2*n+3)*g,C,A,_,_,t,h,zc,xa,two,one,.inr ⟨by omega,rfl⟩,
    by omega,by omega,by omega,by omega,fun big cut => ?_⟩
  have := far big cut
  omega

#print axioms hb_terminal

end FiveSeedForest
