import TamariskFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Tamarisk (d j u q w A n X v L Y : ℕ) : Prop where
  small : L<2^u
  pay : L+2*A=A^2*q
  width : w≤n
  split : d=A+2^n*X
  ox : Odd X
  time : 2*n=u+v
  pos : 0<v
  sum : d+L=2^u*Y
  id : d*Y=A^2*(2^j-d)^2+2^v*X^2
  oy : Odd Y
  legal : Ivy (Y-1)
  phase : A%15=1

theorem tamarisk_label (H : Sweetpea e d j h u g m q) (cap : 4*p+g≤u)
    (lo : u<2*w) (hi : w≤u) (ap : 0<A) (size : A≤2^p)
    (md : d ≡ A [MOD 2^w]) :
    ∃ n X v L Y, Tamarisk d j u q w A n X v L Y := by
  obtain ⟨qp,od,oa,fo,lt,am⟩ := tamarisk_scale H cap lo hi ap size md
  obtain ⟨L,pay,small⟩ := tamarisk_small H.scale cap qp H.upper ap size
  obtain ⟨n,X,nw,ox,ds⟩ := tamarisk_factor lt md
  let v := 2*n-u
  have time : 2*n=u+v := by unfold v;omega
  have vp : 0<v := by omega
  obtain ⟨Y,eq,id⟩ := tamarisk_quotient od (tamarisk_identity H.lower.first ds pay time)
  have oy : Odd Y := by
    have prod : Odd (A^2*(2^j-d)^2) := oa.pow.mul fo.pow
    have even : 2∣2^v*X^2 := dvd_mul_of_dvd_left (dvd_pow_self _ vp.ne') _
    have odd : Odd (d*Y) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp prod;omega)
    exact (Nat.odd_mul.mp odd).2
  exact ⟨n,X,v,L,Y,small,pay,nw,ds,ox,time,vp,eq,id,oy,
    tamarisk_tail H.legal od.pos eq small oy,am⟩

#print axioms tamarisk_label

end FiveSeedForest
