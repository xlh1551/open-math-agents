import LobeliaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def LbPhase (j u n w : ℕ) : Prop :=
  u-w<w ∧ u≤3*(u-w)+2 ∧ j%4=3 ∧ n%6=5 ∧ ((u-w)%4=3 ∨ (u-w)%4=1)

theorem lb_terminal {x y z : ℤ} (S : RoseState u q w x y) (oq : Odd q)
    (legal : Ivy (d-1)) (dp : 0<d) (inv : q*d ≡ 1 [MOD 2^u])
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (xp : 0<x) (zp : 0<z)
    (xa : x.natAbs<2^A) (zc : z.natAbs<2^C) (wu : w<u)
    (one : 0<A) (two : 0<C)
    (left : 4*A+u=2*w+(2*n+1)*g) (right : 4*C+2*w=u+(2*n+3)*g)
    (form : j=n*u+w) (split : e=2*j+u) (ou : Odd u)
    (xx : x ≡ kaX (j%4) (u%4) (n%24) [ZMOD 15])
    (zz : z ≡ kaZ (j%4) (u%4) (n%24) (w%4) [ZMOD 15])
    (large : 3*g<u) (gp : 3≤g) (near : (4*e+u)*g≤3*u^2)
    (mid : u≤4*min w (u-w)) : LbPhase j u n w := by
  have sum : A+C=(n+1)*g := by nlinarith only [left,right]
  have shape : e=2*(n*u+w)+u := by rw [←form];exact split
  have xm := lb_abs xp xx
  have zm := lb_abs zp zz
  obtain ⟨t,⟨mw,h⟩|⟨mw,h⟩⟩ := iris_terminal S wu.le oq id xp zp
  · obtain ⟨lo,far⟩ := iris_exponents h legal dp oq inv xa zc
    have term : HbTerminal u g q n w w ((2*n+1)*g) A C x.natAbs z.natAbs t := by
      refine ⟨h,xa,zc,one,two,.inl ⟨rfl,rfl⟩,by omega,left,sum,by omega,fun big cut => ?_⟩
      have := far big cut
      omega
    have pass := (jb_phase term shape (by omega) near (by omega) (by omega) legal dp oq inv).2
    exact False.elim (ka_left ou form h xm zm pass)
  obtain ⟨lo,far⟩ := iris_exponents h legal dp oq inv zc xa
  have term : HbTerminal u g q n w (u-w) ((2*n+3)*g) C A z.natAbs x.natAbs t := by
    refine ⟨h,zc,xa,two,one,.inr ⟨by omega,rfl⟩,by omega,by omega,by omega,by omega,fun big cut => ?_⟩
    have := far big cut
    omega
  obtain ⟨close,pass⟩ := jb_phase term shape (by omega) near (by omega) (by omega) legal dp oq inv
  obtain ⟨jr,nr,mr⟩ := ka_right ou form wu h zm xm pass
  exact ⟨by have := Nat.odd_iff.mp ou;omega,close,jr,nr,by omega⟩

#print axioms lb_terminal

end FiveSeedForest
