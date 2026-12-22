import ResedaWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure RdTerminal (d u g q N w r m A C a b T : ℕ) : Prop where
  raw : IrisTerminal u q m a b T
  xa : a<2^A
  zb : b<2^C
  one : 0<A
  two : 0<C
  side : (w=m ∧ 4*A+u+g=2*m+2*(A+C) ∧ 2^w∣a+d^N) ∨
    (w+m=u ∧ 4*A+u=2*m+2*(A+C)+g ∧ 2^w∣b+d^N)
  half : 2*m≤u
  total : A+C+2*r=N*g
  lower : 2*N≤A+C
  small : m<A+C
  far : 3≤m → 3*m+3≤u → 2*m<A+C+2*A

theorem rd_size (H : RdTerminal d u g q N w r m A C a b T) : 2^m*T<2^(A+C) := by
  have ap := H.raw.ap
  rw [←H.raw.link,pow_add]
  nlinarith only [ap,Nat.zero_le b,
    Nat.mul_le_mul (show a+1≤_ from H.xa) (show b+1≤_ from H.zb)]

theorem rd_terminal {x y z : ℤ} (S : RoseState u q w x y) (oq : Odd q)
    (legal : Ivy (d-1)) (dp : 0<d) (inv : q*d ≡ 1 [MOD 2^u])
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (xp : 0<x) (zp : 0<z)
    (xa : x.natAbs<2^A) (zc : z.natAbs<2^C) (wu : w<u)
    (one : 0<A) (two : 0<C)
    (left : 4*A+4*r+u=2*w+(2*n+1)*g) (right : 4*C+4*r+2*w=u+(2*n+3)*g)
    (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u])
    (room : 2*(n+1)+2*r≤(n+1)*g) :
    ∃m A C a b T,RdTerminal d u g q (n+1) w r m A C a b T := by
  have sum : A+C+2*r=(n+1)*g := by nlinarith only [left,right]
  have residue := rd_reverse id xp wu.le inv rev
  have ab : 4*A+u+g=2*w+2*(A+C) := by nlinarith only [left,sum]
  have cd : 4*C+u=2*(u-w)+2*(C+A)+g := by
    nlinarith only [right,sum,Nat.sub_add_cancel wu.le]
  obtain ⟨t,⟨mw,h⟩|⟨mw,h⟩⟩ := iris_terminal S wu.le oq id xp zp
  · obtain ⟨lo,far⟩ := iris_exponents h legal dp oq inv xa zc
    exact ⟨w,A,C,_,_,t,h,xa,zc,one,two,.inl ⟨rfl,ab,residue⟩,by omega,
      sum,by omega,lo,far⟩
  obtain ⟨lo,far⟩ := iris_exponents h legal dp oq inv zc xa
  exact ⟨u-w,C,A,_,_,t,h,zc,xa,two,one,.inr ⟨by omega,cd,residue⟩,by omega,
    by omega,by omega,lo,far⟩

#print axioms rd_size
#print axioms rd_terminal

end FiveSeedForest
